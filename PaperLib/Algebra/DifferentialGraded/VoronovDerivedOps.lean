module

public import PaperLib.Algebra.DifferentialGraded.Voronov
public import PaperLib.Algebra.DifferentialGraded.ShiftedLie

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Homogeneous Operations for Voronov's Full Derived $L_\infty[1]$-Algebra

This module constructs the homogeneous $k$-ary multilinear operations `LInfinity.derivedHomOp` on
`L'[1] ⊕ a` for a degree-`0` graded Lie algebra `(L, ℒ, bracket)` equipped with
`V : VoronovQuadruple ℒ bracket` and a `[Δ, -]`-stable graded Lie subalgebra `L' ⊆ L`
(Voronov 2005), together with their evaluation lemmas, Koszul symmetry `derivedHomOp_symm`, and
the multilinearized higher Jacobi sum `LInfinity.derivedJacobiSumMultilinear`.

## Main declarations

* `LInfinity.derivedHomOp`, `LInfinity.derivedHomOp_zero`, `LInfinity.derivedHomOp_one_apply`,
  `LInfinity.derivedHomOp_two_apply`, `LInfinity.derivedHomOp_ge_three_fst`,
  `LInfinity.derivedHomOp_snd_apply`, `LInfinity.derivedHomOp_symm`.
* `LInfinity.derivedHomOp_cast`, `LInfinity.derivedHomOp_of_all_fst_zero`,
  `LInfinity.derivedHomOp_snd_eq_zero_of_two_snd_zero`,
  `LInfinity.derivedHomOp_eq_zero_of_ge_three_of_two_snd_zero`,
  `LInfinity.derivedHomOp_of_one_left_zero`, `LInfinity.derivedHomOp_of_one_left_one`.
* `LInfinity.derivedJacobiSumMultilinear`, `LInfinity.derivedJacobiSumMultilinear_apply`,
  `LInfinity.derivedJacobiSumMultilinear_congr`.
-/

public section

open scoped BigOperators DirectSum

namespace LInfinity

universe u v w

/-! ### 1. Homogeneous derived operations `derivedHomOp` on `L'[1] ⊕ a` -/

section DerivedHomOp

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
  {ℒ : ℤ → Submodule R L} [DirectSum.Decomposition ℒ] {bracket : L →ₗ[R] L →ₗ[R] L}
  [hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket]
  (V : VoronovQuadruple ℒ bracket)
  (L' : Submodule R L) [hL' : IsGradedLieSubalgebra ℒ bracket L']
  (hΔL' : ∀ ⦃x : L⦄, x ∈ L' → bracket V.delta x ∈ L')

omit hL' in
private lemma snd_val_update {k : ℕ} [DecidableEq (Fin k)] {d : Fin k → ℤ}
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) (r : Fin k)
    (y : ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) :
    (fun s ↦ (Function.update z r y s).2.1) =
      Function.update (fun s ↦ (z s).2.1) r y.2.1 := by
  ext s; dsimp [Function.update]; split_ifs with h <;> [subst h; skip] <;> rfl

omit hL' in
private lemma snd_succAbove_val_update {m : ℕ} [DecidableEq (Fin (m + 1))]
    [DecidableEq (Fin m)] {d : Fin (m + 1) → ℤ}
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) (r s : Fin (m + 1))
    (j₀ : Fin m) (hj₀ : r.succAbove j₀ = s)
    (y : ↥(L' ⊓ ℒ (d s + 1)) × ↥(ℒ (d s) ⊓ V.a)) :
    (fun j ↦ (Function.update z s y (r.succAbove j)).2.1) =
      Function.update (fun j ↦ (z (r.succAbove j)).2.1) j₀ y.2.1 := by
  ext j; by_cases hj : j = j₀
  · subst hj; rw [hj₀, Function.update_self, Function.update_self]
  · have hne : r.succAbove j ≠ s := by
      rw [← hj₀]; exact Fin.succAbove_right_injective.ne hj
    rw [Function.update_of_ne hne, Function.update_of_ne hj]

private def derivedHomOpFst : ∀ (k : ℕ) (d : Fin k → ℤ),
    MultilinearMap (RingHom.id R) (fun r : Fin k ↦ ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a))
      (↥(L' ⊓ ℒ ((∑ r, d r) + 1 + 1)))
  | 0, _ => 0
  | 1, d =>
    MultilinearMap.codRestrict
      ({ toFun := fun z ↦ -bracket V.delta (z 0).1.1
         map_update_add' := fun {_} z r y₁ y₂ ↦ by
           fin_cases r; simp [Function.update, map_add, add_comm]
         map_update_smul' := fun {_} z r c y ↦ by
           fin_cases r; simp [Function.update, map_smul, smul_neg] } :
        MultilinearMap (RingHom.id R) (fun r : Fin 1 ↦ ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) L)
      (L' ⊓ ℒ ((∑ r, d r) + 1 + 1))
      (fun z ↦ by
        simp only [MultilinearMap.coe_mk]
        refine Submodule.neg_mem _ ⟨hΔL' (z 0).1.2.1, ?_⟩
        have hmem := hL.bracket_mem V.delta_mem_one (z 0).1.2.2
        rw [Fin.sum_univ_one]
        rw [add_zero] at hmem
        rwa [show 1 + (d 0 + 1) = d 0 + 1 + 1 from by ring] at hmem)
  | 2, d =>
    MultilinearMap.codRestrict
      ({ toFun := fun z ↦ (d 0 + 1).negOnePow • bracket (z 0).1.1 (z 1).1.1
         map_update_add' := fun {_} z r y₁ y₂ ↦ by
           fin_cases r <;> simp [Function.update, map_add, smul_add]
         map_update_smul' := fun {_} z r c y ↦ by
           fin_cases r <;> simp [Function.update, map_smul, smul_comm c] } :
        MultilinearMap (RingHom.id R) (fun r : Fin 2 ↦ ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) L)
      (L' ⊓ ℒ ((∑ r, d r) + 1 + 1))
      (fun z ↦ by
        simp only [MultilinearMap.coe_mk, Units.smul_def, ← Int.cast_smul_eq_zsmul R]
        refine Submodule.smul_mem _ _ ⟨hL'.bracket_mem (z 0).1.2.1 (z 1).1.2.1, ?_⟩
        have hmem := hL.bracket_mem (z 0).1.2.2 (z 1).1.2.2
        rw [Fin.sum_univ_two]
        rw [add_zero] at hmem
        rwa [show d 0 + 1 + (d 1 + 1) = d 0 + d 1 + 1 + 1 from by ring] at hmem)
  | _ + 3, _ => 0

omit hL' in
private lemma derivedHomOpSnd_delta_mem {m : ℕ} (d : Fin (m + 1) → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) :
    V.proj (iterBracket bracket V.delta fun r ↦ (z r).2.1) ∈
      ℒ ((∑ r, d r) + 1) ⊓ V.a :=
  ⟨V.proj_homogeneous (by
    simpa only [add_comm 1 (∑ r, d r)] using
      iterBracket_mem bracket V.delta_mem_one fun r ↦ (z r).2.2.1),
   V.proj_mem_a _⟩

omit hL' in
private lemma derivedHomOpSnd_slot_mem {m : ℕ} (d : Fin (m + 1) → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) (r : Fin (m + 1)) :
    V.proj (iterBracket bracket (z r).1.1 fun j ↦ (z (r.succAbove j)).2.1) ∈
      ℒ ((∑ s, d s) + 1) ⊓ V.a := by
  refine ⟨V.proj_homogeneous ?_, V.proj_mem_a _⟩
  have hmem := iterBracket_mem bracket (z r).1.2.2 fun j ↦ (z (r.succAbove j)).2.2.1
  have hsum : d r + 1 + ∑ j : Fin m, d (r.succAbove j) = (∑ s, d s) + 1 := by
    rw [Fin.sum_univ_succAbove d r]; ring
  rwa [hsum] at hmem

private def derivedHomOpSndDelta {m : ℕ} (d : Fin (m + 1) → ℤ) :
    MultilinearMap (RingHom.id R) (fun r : Fin (m + 1) ↦ ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a))
      (↥(ℒ ((∑ r, d r) + 1) ⊓ V.a)) where
  toFun z := ⟨V.proj (iterBracket bracket V.delta fun r ↦ (z r).2.1),
    derivedHomOpSnd_delta_mem V L' d z⟩
  map_update_add' {_} z r y₁ y₂ := by
    ext; rw [Submodule.coe_add]; dsimp only
    simp_rw [snd_val_update, Prod.snd_add, Submodule.coe_add]
    rw [iterBracket_update_add bracket V.delta _ r, map_add]
  map_update_smul' {_} z r c y := by
    ext; rw [SetLike.val_smul]; dsimp only
    simp_rw [snd_val_update, Prod.smul_snd, SetLike.val_smul]
    rw [iterBracket_update_smul bracket V.delta _ r, map_smul, RingHom.id_apply]

private def derivedHomOpSndTerm {m : ℕ} (d : Fin (m + 1) → ℤ) (r : Fin (m + 1)) :
    MultilinearMap (RingHom.id R) (fun r : Fin (m + 1) ↦ ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a))
      (↥(ℒ ((∑ r, d r) + 1) ⊓ V.a)) where
  toFun z := ⟨V.proj (iterBracket bracket (z r).1.1 fun j ↦ (z (r.succAbove j)).2.1),
    derivedHomOpSnd_slot_mem V L' d z r⟩
  map_update_add' {_} z s y₁ y₂ := by
    ext; rw [Submodule.coe_add]; dsimp only
    by_cases hsr : s = r
    · subst hsr
      have harg : (fun j ↦ (Function.update z s (y₁ + y₂) (s.succAbove j)).2.1) =
          fun j ↦ (z (s.succAbove j)).2.1 := funext fun j ↦ by
        rw [Function.update_of_ne (Fin.succAbove_ne s j)]
      have harg₁ : (fun j ↦ (Function.update z s y₁ (s.succAbove j)).2.1) =
          fun j ↦ (z (s.succAbove j)).2.1 := funext fun j ↦ by
        rw [Function.update_of_ne (Fin.succAbove_ne s j)]
      have harg₂ : (fun j ↦ (Function.update z s y₂ (s.succAbove j)).2.1) =
          fun j ↦ (z (s.succAbove j)).2.1 := funext fun j ↦ by
        rw [Function.update_of_ne (Fin.succAbove_ne s j)]
      rw [harg, harg₁, harg₂, Function.update_self, Function.update_self, Function.update_self,
        Prod.fst_add, Submodule.coe_add, iterBracket_add_left, map_add]
    · obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hsr
      simp_rw [Function.update_of_ne (Ne.symm hsr)]
      rw [snd_succAbove_val_update V L' z r s j₀ hj₀ (y₁ + y₂),
        snd_succAbove_val_update V L' z r s j₀ hj₀ y₁,
        snd_succAbove_val_update V L' z r s j₀ hj₀ y₂,
        Prod.snd_add, Submodule.coe_add, iterBracket_update_add bracket (z r).1.1 _ j₀, map_add]
  map_update_smul' {_} z s c y := by
    ext; rw [SetLike.val_smul]; dsimp only
    by_cases hsr : s = r
    · subst hsr
      have harg : (fun j ↦ (Function.update z s (c • y) (s.succAbove j)).2.1) =
          fun j ↦ (z (s.succAbove j)).2.1 := funext fun j ↦ by
        rw [Function.update_of_ne (Fin.succAbove_ne s j)]
      have harg₁ : (fun j ↦ (Function.update z s y (s.succAbove j)).2.1) =
          fun j ↦ (z (s.succAbove j)).2.1 := funext fun j ↦ by
        rw [Function.update_of_ne (Fin.succAbove_ne s j)]
      rw [harg, harg₁, Function.update_self, Function.update_self,
        Prod.smul_fst, SetLike.val_smul, iterBracket_smul_left, map_smul, RingHom.id_apply]
    · obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hsr
      simp_rw [Function.update_of_ne (Ne.symm hsr)]
      rw [snd_succAbove_val_update V L' z r s j₀ hj₀ (c • y),
        snd_succAbove_val_update V L' z r s j₀ hj₀ y,
        Prod.smul_snd, SetLike.val_smul, iterBracket_update_smul bracket (z r).1.1 _ j₀, map_smul,
        RingHom.id_apply]

private def derivedHomOpSnd {m : ℕ} (d : Fin (m + 1) → ℤ) :
    MultilinearMap (RingHom.id R) (fun r : Fin (m + 1) ↦ ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a))
      (↥(ℒ ((∑ r, d r) + 1) ⊓ V.a)) :=
  derivedHomOpSndDelta V L' d +
    ∑ r : Fin (m + 1), (d r * ∑ s ∈ Finset.Iio r, d s).negOnePow •
      derivedHomOpSndTerm V L' d r

/-- Homogeneous `k`-ary multilinear operation of Voronov's derived $L_\infty[1]$-algebra on
`L'[1] ⊕ V.a`. -/
def derivedHomOp : ∀ (k : ℕ) (d : Fin k → ℤ),
    MultilinearMap (RingHom.id R) (fun r : Fin k ↦ ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a))
      (↥(L' ⊓ ℒ ((∑ r, d r) + 1 + 1)) × ↥(ℒ ((∑ r, d r) + 1) ⊓ V.a))
  | 0, _ => 0
  | m + 1, d => (derivedHomOpFst V L' hΔL' (m + 1) d).prod (derivedHomOpSnd V L' d)

/-- Vanishing of `derivedHomOp` in arity `0`. -/
@[simp] theorem derivedHomOp_zero (d : Fin 0 → ℤ) : derivedHomOp V L' hΔL' 0 d = 0 := by rfl

/-- Evaluation of `derivedHomOp` in arity `1`. -/
@[simp] theorem derivedHomOp_one_apply (d : Fin 1 → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) :
    ((derivedHomOp V L' hΔL' 1 d z).1 : L) = -bracket V.delta (z 0).1.1 ∧
      ((derivedHomOp V L' hΔL' 1 d z).2 : L) =
        V.proj (bracket V.delta (z 0).2.1) + V.proj (z 0).1.1 := by
  refine ⟨rfl, ?_⟩
  change V.proj (iterBracket bracket V.delta fun r : Fin 1 ↦ (z r).2.1) +
      ((∑ r : Fin 1, (d r * ∑ s ∈ Finset.Iio r, d s).negOnePow •
        derivedHomOpSndTerm V L' d r) z : L) = _
  rw [sum_apply, Submodule.coe_sum, Fin.sum_univ_one]
  simp [derivedHomOpSndTerm, iterBracket_succ, iterBracket_zero,
    show Finset.Iio (0 : Fin 1) = ∅ from by decide]

/-- Evaluation of `derivedHomOp` in arity `2`. -/
@[simp] theorem derivedHomOp_two_apply (d : Fin 2 → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) :
    ((derivedHomOp V L' hΔL' 2 d z).1 : L) =
        (d 0 + 1).negOnePow • bracket (z 0).1.1 (z 1).1.1 ∧
      ((derivedHomOp V L' hΔL' 2 d z).2 : L) =
        V.proj (bracket (bracket V.delta (z 0).2.1) (z 1).2.1) +
          (V.proj (bracket (z 0).1.1 (z 1).2.1) +
            (d 1 * d 0).negOnePow • V.proj (bracket (z 1).1.1 (z 0).2.1)) := by
  refine ⟨rfl, ?_⟩
  change V.proj (iterBracket bracket V.delta fun r : Fin 2 ↦ (z r).2.1) +
      ((∑ r : Fin 2, (d r * ∑ s ∈ Finset.Iio r, d s).negOnePow •
        derivedHomOpSndTerm V L' d r) z : L) = _
  rw [sum_apply, Submodule.coe_sum, Fin.sum_univ_two]
  have hz10 : ((z ((1 : Fin 2).succAbove 0)).2 : L) = (z 0).2 :=
    congrArg (fun r ↦ (z r).2.1) (by decide : (1 : Fin 2).succAbove 0 = 0)
  simp [derivedHomOpSndTerm, iterBracket_succ, iterBracket_zero, Fin.tail,
    show Finset.Iio (0 : Fin 2) = ∅ from by decide,
    show Finset.Iio (1 : Fin 2) = {0} from by decide, Units.smul_def, hz10]

/-- Vanishing of the `L'[1]`-component of `derivedHomOp` in arities `k ≥ 3`. -/
@[simp] theorem derivedHomOp_ge_three_fst {k : ℕ} (hk : 3 ≤ k) (d : Fin k → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) :
    (derivedHomOp V L' hΔL' k d z).1 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  rfl

/-- Evaluation of the `V.a`-component of `derivedHomOp` in arities `m + 1 ≥ 1`. -/
theorem derivedHomOp_snd_apply {m : ℕ} (d : Fin (m + 1) → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) :
    ((derivedHomOp V L' hΔL' (m + 1) d z).2 : L) =
      V.proj (iterBracket bracket V.delta fun r ↦ (z r).2.1) +
        ∑ r : Fin (m + 1), (d r * ∑ s ∈ Finset.Iio r, d s).negOnePow •
          V.proj (iterBracket bracket (z r).1.1 fun j ↦ (z (r.succAbove j)).2.1) := by
  change V.proj (iterBracket bracket V.delta fun r ↦ (z r).2.1) +
      ((∑ r : Fin (m + 1), (d r * ∑ s ∈ Finset.Iio r, d s).negOnePow •
        derivedHomOpSndTerm V L' d r) z : ↥(ℒ ((∑ r, d r) + 1) ⊓ V.a)).1 = _
  congr 1
  rw [sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_apply, Units.smul_def]; rfl

omit hL' hΔL' in
private lemma directSum_of_derived_eq_smul :
    ∀ {i₁ i₂ : ℤ} (_ : i₁ = i₂) (c : ℤˣ)
      (y₁ : ↥(L' ⊓ ℒ (i₁ + 1)) × ↥(ℒ i₁ ⊓ V.a))
      (y₂ : ↥(L' ⊓ ℒ (i₂ + 1)) × ↥(ℒ i₂ ⊓ V.a)),
      (y₁.1 : L) = c • (y₂.1 : L) → (y₁.2 : L) = c • (y₂.2 : L) →
        DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) i₁ y₁ =
          c • DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) i₂ y₂
  | _, _, rfl, c, y₁, y₂, h₁, h₂ => by
    have hy : y₁ = c • y₂ := Prod.ext
      (Subtype.ext (by simpa [Units.smul_def] using h₁))
      (Subtype.ext (by simpa [Units.smul_def] using h₂))
    rw [hy, Units.smul_def, Units.smul_def, map_zsmul]

private lemma sum_iio_swap_ne {m : ℕ} (d : Fin (m + 1) → ℤ) {i j r : Fin (m + 1)}
    (hj : j.1 = i.1 + 1) (hri : r ≠ i) (hrj : r ≠ j) :
    ∑ s ∈ Finset.Iio r, d (Equiv.swap i j s) = ∑ s ∈ Finset.Iio r, d s := by
  let τ := Equiv.swap i j
  refine Finset.sum_bij (fun s _ ↦ τ s) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ τ.injective h)
    (fun s hs ↦ ⟨τ s, ?_, by simp [τ]⟩) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_Iio, Fin.lt_def] at hs ⊢
    by_cases hsi : s = i
    · subst hsi; simp only [τ, Equiv.swap_apply_left]; omega
    · by_cases hsj : s = j
      · subst hsj; simp only [τ, Equiv.swap_apply_right]; omega
      · simp only [τ, Equiv.swap_apply_of_ne_of_ne hsi hsj]; exact hs
  · simp only [Finset.mem_Iio, Fin.lt_def] at hs ⊢
    by_cases hsi : s = i
    · subst hsi; simp only [τ, Equiv.swap_apply_left]; omega
    · by_cases hsj : s = j
      · subst hsj; simp only [τ, Equiv.swap_apply_right]; omega
      · simp only [τ, Equiv.swap_apply_of_ne_of_ne hsi hsj]; exact hs

private lemma swap_succAbove_of_adj {m : ℕ} {i j : Fin (m + 1)} (hj : j.1 = i.1 + 1)
    (u : Fin m) : Equiv.swap i j (j.succAbove u) = i.succAbove u := by
  by_cases h1 : u.1 < i.1
  · have hlt_i : u.castSucc < i := by simp [Fin.lt_def, h1]
    have hlt_j : u.castSucc < j := by simp [Fin.lt_def]; omega
    rw [Fin.succAbove_of_castSucc_lt j u hlt_j, Fin.succAbove_of_castSucc_lt i u hlt_i]
    exact Equiv.swap_apply_of_ne_of_ne hlt_i.ne hlt_j.ne
  · by_cases h2 : u.1 = i.1
    · have hlt_j : u.castSucc < j := by simp [Fin.lt_def, hj, h2]
      have hle_i : i ≤ u.castSucc := by simp [Fin.le_def, h2]
      have heq_i : u.castSucc = i := Fin.ext h2
      have heq_j : u.succ = j := Fin.ext (by simp [hj, h2])
      rw [Fin.succAbove_of_castSucc_lt j u hlt_j, Fin.succAbove_of_le_castSucc i u hle_i,
        heq_i, heq_j, Equiv.swap_apply_left]
    · have hle_j : j ≤ u.castSucc := by simp [Fin.le_def]; omega
      have hle_i : i ≤ u.castSucc := by simp [Fin.le_def]; omega
      have hne_i : u.succ ≠ i := by simp [Fin.ext_iff]; omega
      have hne_j : u.succ ≠ j := by simp [Fin.ext_iff]; omega
      rw [Fin.succAbove_of_le_castSucc j u hle_j, Fin.succAbove_of_le_castSucc i u hle_i,
        Equiv.swap_apply_of_ne_of_ne hne_i hne_j]

private lemma swap_succAbove_ne {m : ℕ} {i j r : Fin (m + 1)} (hj : j.1 = i.1 + 1)
    (hri : r ≠ i) (hrj : r ≠ j) :
    ∃ (i' j' : Fin m), j'.1 = i'.1 + 1 ∧ r.succAbove i' = i ∧ r.succAbove j' = j ∧
      ∀ u : Fin m, Equiv.swap i j (r.succAbove u) = r.succAbove (Equiv.swap i' j' u) := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  rcases lt_or_gt_of_ne hri.symm with hir | hri'
  · have hjr : j < r := Fin.lt_def.mpr (by
      have h1 : i.1 < r.1 := hir
      have h2 : r.1 ≠ j.1 := fun h ↦ hrj (Fin.ext h)
      omega)
    let i' : Fin m := ⟨i.1, by have := r.isLt; omega⟩
    let j' : Fin m := ⟨j.1, by have := r.isLt; omega⟩
    have hi' : r.succAbove i' = i := by
      rw [Fin.succAbove_of_castSucc_lt r i' (Fin.lt_def.mpr hir)]; rfl
    have hj' : r.succAbove j' = j := by
      rw [Fin.succAbove_of_castSucc_lt r j' (Fin.lt_def.mpr hjr)]; rfl
    refine ⟨i', j', hj, hi', hj', fun u ↦ ?_⟩
    by_cases hui : u = i'
    · subst hui; rw [hi', Equiv.swap_apply_left, Equiv.swap_apply_left, hj']
    · by_cases huj : u = j'
      · subst huj; rw [hj', Equiv.swap_apply_right, Equiv.swap_apply_right, hi']
      · have h1 : r.succAbove u ≠ i := by rw [← hi']; exact Fin.succAbove_right_injective.ne hui
        have h2 : r.succAbove u ≠ j := by rw [← hj']; exact Fin.succAbove_right_injective.ne huj
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hui huj]
  · have hrj : r < j := Fin.lt_def.mpr (by have h1 : r.1 < i.1 := hri'; omega)
    let i' : Fin m := ⟨i.1 - 1, by have := j.isLt; omega⟩
    let j' : Fin m := ⟨j.1 - 1, by have := j.isLt; omega⟩
    have hi' : r.succAbove i' = i := by
      rw [Fin.succAbove_of_le_castSucc r i' (by
        simp [Fin.le_def, i']; have h1 : r.1 < i.1 := hri'; omega)]
      ext; simp only [Fin.val_succ, i']; have h1 : r.1 < i.1 := hri'; omega
    have hj' : r.succAbove j' = j := by
      rw [Fin.succAbove_of_le_castSucc r j' (by
        simp [Fin.le_def, j']; have h1 : r.1 < j.1 := hrj; omega)]
      ext; simp only [Fin.val_succ, j']; have h1 : r.1 < j.1 := hrj; omega
    refine ⟨i', j', by simp only [i', j']; omega, hi', hj', fun u ↦ ?_⟩
    by_cases hui : u = i'
    · subst hui; rw [hi', Equiv.swap_apply_left, Equiv.swap_apply_left, hj']
    · by_cases huj : u = j'
      · subst huj; rw [hj', Equiv.swap_apply_right, Equiv.swap_apply_right, hi']
      · have h1 : r.succAbove u ≠ i := by rw [← hi']; exact Fin.succAbove_right_injective.ne hui
        have h2 : r.succAbove u ≠ j := by rw [← hj']; exact Fin.succAbove_right_injective.ne huj
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hui huj]

private lemma derivedHomOp_swap_adj {k : ℕ} (d : Fin k → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) (i j : Fin k)
    (hj : j.1 = i.1 + 1) :
    DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a))
        ((∑ r, (d ∘ Equiv.swap i j) r) + 1)
        (derivedHomOp V L' hΔL' k (d ∘ Equiv.swap i j) fun r ↦ z (Equiv.swap i j r)) =
      (d i * d j).negOnePow •
        DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) ((∑ r, d r) + 1)
          (derivedHomOp V L' hΔL' k d z) := by
  refine directSum_of_derived_eq_smul V L'
    (congrArg (· + 1) (Equiv.sum_comp (Equiv.swap i j) d)) _ _ _ ?_ ?_
  · match k with
    | 0 => exact Fin.elim0 i
    | 1 => have := i.isLt; have := j.isLt; omega
    | 2 =>
      obtain rfl : i = 0 := Fin.ext (by have := j.isLt; omega)
      obtain rfl : j = 1 := Fin.ext (by simpa using hj)
      rw [(derivedHomOp_two_apply V L' hΔL' _ _).1, (derivedHomOp_two_apply V L' hΔL' d z).1]
      have hd0 : ((d ∘ Equiv.swap (0 : Fin 2) 1) 0 + 1).negOnePow = (d 1 + 1).negOnePow := by
        simp [Equiv.swap_apply_left]
      have hz0 : ((z (Equiv.swap (0 : Fin 2) 1 0)).1 : L) = (z 1).1 :=
        congrArg (fun r ↦ (z r).1.1) (Equiv.swap_apply_left 0 1)
      have hz1 : ((z (Equiv.swap (0 : Fin 2) 1 1)).1 : L) = (z 0).1 :=
        congrArg (fun r ↦ (z r).1.1) (Equiv.swap_apply_right 0 1)
      have hsk := hL.skew (z 0).1.2.2 (z 1).1.2.2
      rw [add_zero] at hsk
      rw [hz0, hz1, hd0, hsk, add_zero, smul_neg, smul_smul, ← Units.neg_smul,
        ← neg_one_mul, ← Int.negOnePow_one, ← Int.negOnePow_add, ← Int.negOnePow_add]
      conv_rhs => rw [smul_smul, ← Int.negOnePow_add]
      congr 1; rw [Int.negOnePow_eq_iff]; exact ⟨d 1 + 1, by ring⟩
    | k' + 3 =>
      rw [derivedHomOp_ge_three_fst (k := k' + 3) V L' hΔL' (Nat.le_add_left 3 k'),
        derivedHomOp_ge_three_fst (k := k' + 3) V L' hΔL' (Nat.le_add_left 3 k')]
      simp
  · rcases k with _ | m
    · exact Fin.elim0 i
    · rw [derivedHomOp_snd_apply, derivedHomOp_snd_apply, smul_add]
      congr 1
      · have hks : koszulPermSign d (Equiv.swap i j) = (d i * d j).negOnePow := by
          obtain ⟨k', rfl⟩ : ∃ k', m = k' + 1 := ⟨m - 1, by have := j.isLt; omega⟩
          let i₀ : Fin (k' + 1) := ⟨i.1, by have := j.isLt; omega⟩
          have hi₀ : i = i₀.castSucc := Fin.ext rfl
          have hj₀ : j = i₀.succ := Fin.ext (by simp [i₀, hj])
          rw [hi₀, hj₀, koszulPermSign_swap_castSucc_succ]
        have ha : (fun r ↦ (z (Equiv.swap i j r)).2.1) =
            fun r ↦ ((z (Equiv.swap i j r)).2 : L) := rfl
        rw [ha, iterBracket_symm V V.delta d (fun r ↦ (z r).2) (Equiv.swap i j), hks,
          LinearMap.map_smul_of_tower]
      · rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.swap i j)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [smul_smul]; dsimp only [Function.comp_apply]
        have hττ : ∀ s, Equiv.swap i j (Equiv.swap i j s) = s := Equiv.swap_apply_self i j
        rw [hττ r]
        by_cases hri : r = i
        · subst hri
          have hτr : Equiv.swap r j r = j := Equiv.swap_apply_left r j
          have hiio : Finset.Iio j = insert r (Finset.Iio r) := by
            ext s; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]; omega
          have hsum_iio : ∑ s ∈ Finset.Iio j, d (Equiv.swap r j s) =
              d j + ∑ s ∈ Finset.Iio r, d s := by
            rw [hiio, Finset.sum_insert (by simp), Equiv.swap_apply_left]
            congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hne₁ : s ≠ r := (Finset.mem_Iio.mp hs).ne
            have hne₂ : s ≠ j := by
              simp only [Finset.mem_Iio, Fin.lt_def] at hs; intro h; subst h; omega
            rw [Equiv.swap_apply_of_ne_of_ne hne₁ hne₂]
          have harg : (fun u ↦ (z (Equiv.swap r j (j.succAbove u))).2.1) =
              fun u ↦ (z (r.succAbove u)).2.1 := funext fun u ↦ by
            rw [swap_succAbove_of_adj hj u]
          rw [hτr, hsum_iio, harg]
          congr 1; rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨0, by ring⟩
        · by_cases hrj : r = j
          · subst hrj
            have hτr : Equiv.swap i r r = i := Equiv.swap_apply_right i r
            have hiio : Finset.Iio r = insert i (Finset.Iio i) := by
              ext s
              simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]; omega
            have hsum_iio : ∑ s ∈ Finset.Iio i, d (Equiv.swap i r s) =
                ∑ s ∈ Finset.Iio i, d s := by
              refine Finset.sum_congr rfl fun s hs ↦ ?_
              have hne₁ : s ≠ i := (Finset.mem_Iio.mp hs).ne
              have hne₂ : s ≠ r := by
                simp only [Finset.mem_Iio, Fin.lt_def] at hs; intro h; subst h; omega
              rw [Equiv.swap_apply_of_ne_of_ne hne₁ hne₂]
            have hsum_rhs : ∑ s ∈ Finset.Iio r, d s = d i + ∑ s ∈ Finset.Iio i, d s := by
              rw [hiio, Finset.sum_insert (by simp)]
            have harg : (fun u ↦ (z (Equiv.swap i r (i.succAbove u))).2.1) =
                fun u ↦ (z (r.succAbove u)).2.1 := funext fun u ↦ by
              exact congrArg (fun q ↦ (z q).2.1) (by
                have h := congrArg (Equiv.swap i r) (swap_succAbove_of_adj hj u)
                simpa using h.symm)
            rw [hτr, hsum_iio, hsum_rhs, harg]
            congr 1; rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨-(d r * d i), by ring⟩
          · have hτr : Equiv.swap i j r = r := Equiv.swap_apply_of_ne_of_ne hri hrj
            obtain ⟨i', j', hij', hi', hj', hswap⟩ := swap_succAbove_ne hj hri hrj
            rw [hτr, sum_iio_swap_ne d hj hri hrj]
            have harg : (fun u ↦ (z (Equiv.swap i j (r.succAbove u))).2.1) =
                fun u ↦ (z (r.succAbove (Equiv.swap i' j' u))).2.1 := funext fun u ↦ by
              rw [hswap u]
            have hsym := iterBracket_symm V (z r).1.1 (fun u ↦ d (r.succAbove u))
              (fun u ↦ (z (r.succAbove u)).2) (Equiv.swap i' j')
            have hks : koszulPermSign (fun u ↦ d (r.succAbove u)) (Equiv.swap i' j') =
                (d i * d j).negOnePow := by
              obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by
                have hlt : j.1 < m + 1 := j.isLt
                have hne₁ : r.1 ≠ i.1 := fun h ↦ hri (Fin.ext h)
                have hne₂ : r.1 ≠ j.1 := fun h ↦ hrj (Fin.ext h)
                omega⟩
              let i₀ : Fin (m' + 1) := ⟨i'.1, by have := j'.isLt; omega⟩
              have hi₀ : i' = i₀.castSucc := Fin.ext rfl
              have hj₀ : j' = i₀.succ := Fin.ext (by simp [i₀, hij'])
              rw [hi₀, hj₀, koszulPermSign_swap_castSucc_succ, ← hi₀, ← hj₀, hi', hj']
            rw [harg, hsym, hks, LinearMap.map_smul_of_tower, smul_smul,
              mul_comm _ (d i * d j).negOnePow]

/-- Koszul graded permutation symmetry of `derivedHomOp`. -/
theorem derivedHomOp_symm (k : ℕ) (d : Fin k → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) (σ : Equiv.Perm (Fin k)) :
    DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) ((∑ r, d (σ r)) + 1)
        (derivedHomOp V L' hΔL' k (d ∘ σ) fun r ↦ z (σ r)) =
      koszulPermSign d σ •
        DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) ((∑ r, d r) + 1)
          (derivedHomOp V L' hΔL' k d z) :=
  koszul_symm_of_adjacent_swap
    (L := fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a))
    (fun d' z' ↦ DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a))
      ((∑ r, d' r) + 1) (derivedHomOp V L' hΔL' k d' z'))
    (fun d' z' i j hj ↦ derivedHomOp_swap_adj V L' hΔL' d' z' i j hj) d z σ

private lemma iterBracket_eq_zero_of_zero :
    ∀ (w : L) {m : ℕ} (x : Fin m → L) (j : Fin m), x j = 0 → iterBracket bracket w x = 0
  | w, _ + 1, x, j, hj => by
    rw [iterBracket_succ]
    cases j using Fin.cases with
    | zero => simp [hj, iterBracket_zero_left]
    | succ j' => exact iterBracket_eq_zero_of_zero (bracket w (x 0)) (Fin.tail x) j' hj

private lemma orderEmb_eq_congr {α : Type*} [LinearOrder α] {S₁ S₂ : Finset α}
    (hS : S₁ = S₂) {k₁ k₂ : ℕ} (h₁ : S₁.card = k₁) (h₂ : S₂.card = k₂) (b : Fin k₁) :
    S₁.orderEmbOfFin h₁ b =
      S₂.orderEmbOfFin h₂ (finCongr (by subst hS; exact h₁.symm.trans h₂) b) := by
  subst hS h₁ h₂; rfl

/-- Reindexing invariance of `derivedHomOp` across equal arities. -/
theorem derivedHomOp_cast {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {d₁ : Fin k₁ → ℤ} {d₂ : Fin k₂ → ℤ} (hd : ∀ a, d₁ a = d₂ (finCongr hk a))
    {z₁ : ∀ a, ↥(L' ⊓ ℒ (d₁ a + 1)) × ↥(ℒ (d₁ a) ⊓ V.a)}
    {z₂ : ∀ b, ↥(L' ⊓ ℒ (d₂ b + 1)) × ↥(ℒ (d₂ b) ⊓ V.a)}
    (hz₁ : ∀ a, (z₁ a).1.1 = (z₂ (finCongr hk a)).1.1)
    (hz₂ : ∀ a, (z₁ a).2.1 = (z₂ (finCongr hk a)).2.1) :
    ((derivedHomOp V L' hΔL' k₁ d₁ z₁).1 : L) = ((derivedHomOp V L' hΔL' k₂ d₂ z₂).1 : L) ∧
      ((derivedHomOp V L' hΔL' k₁ d₁ z₁).2 : L) = ((derivedHomOp V L' hΔL' k₂ d₂ z₂).2 : L) := by
  subst hk
  have hd' : d₁ = d₂ := funext hd
  subst hd'
  have hz' : z₁ = z₂ := funext fun a ↦
    Prod.ext (Subtype.ext (hz₁ a)) (Subtype.ext (hz₂ a))
  subst hz'; exact ⟨rfl, rfl⟩

/-- Evaluation of `derivedHomOp` when every input lies in `V.a`. -/
theorem derivedHomOp_of_all_fst_zero {k : ℕ} (hk : 1 ≤ k) (d : Fin k → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) (hz : ∀ r, (z r).1 = 0) :
    (derivedHomOp V L' hΔL' k d z).1 = 0 ∧
      ((derivedHomOp V L' hΔL' k d z).2 : L) =
        V.proj (iterBracket bracket V.delta fun r ↦ (z r).2.1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  constructor
  · ext
    rcases m with _ | _ | m
    · simp [hz 0]
    · simp [hz 0]
    · simp [derivedHomOp_ge_three_fst]
  · rw [derivedHomOp_snd_apply]
    have h0 : ∑ r : Fin (m + 1), (d r * ∑ s ∈ Finset.Iio r, d s).negOnePow •
        V.proj (iterBracket bracket (z r).1.1 fun j ↦ (z (r.succAbove j)).2.1) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [hz r, iterBracket_zero_left]
    rw [h0, add_zero]

/-- Vanishing of the `V.a`-component of `derivedHomOp` when at least two inputs lie in `L'[1]`. -/
theorem derivedHomOp_snd_eq_zero_of_two_snd_zero {k : ℕ} (hk : 1 ≤ k) (d : Fin k → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) {r₁ r₂ : Fin k} (hne : r₁ ≠ r₂)
    (h₁ : (z r₁).2 = 0) (h₂ : (z r₂).2 = 0) :
    (derivedHomOp V L' hΔL' k d z).2 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  ext; rw [ZeroMemClass.coe_zero, derivedHomOp_snd_apply]
  have hd : iterBracket bracket V.delta (fun r ↦ (z r).2.1) = 0 :=
    iterBracket_eq_zero_of_zero V.delta _ r₁ (by simp [h₁])
  have hs : ∑ r : Fin (m + 1), (d r * ∑ s ∈ Finset.Iio r, d s).negOnePow •
      V.proj (iterBracket bracket (z r).1.1 fun j ↦ (z (r.succAbove j)).2.1) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hz : ∃ j : Fin m, (z (r.succAbove j)).2.1 = 0 := by
      by_cases hrr₁ : r = r₁
      · subst hrr₁; obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne.symm
        exact ⟨j, by rw [hj, h₂]; rfl⟩
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hrr₁)
        exact ⟨j, by rw [hj, h₁]; rfl⟩
    obtain ⟨j, hj⟩ := hz
    rw [iterBracket_eq_zero_of_zero _ _ j hj, map_zero, smul_zero]
  rw [hd, map_zero, hs, add_zero]

/-- Vanishing of `derivedHomOp` in arities `k ≥ 3` when at least two inputs lie in `L'[1]`. -/
theorem derivedHomOp_eq_zero_of_ge_three_of_two_snd_zero {k : ℕ} (hk : 3 ≤ k)
    (d : Fin k → ℤ) (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a))
    {r₁ r₂ : Fin k} (hne : r₁ ≠ r₂) (h₁ : (z r₁).2 = 0) (h₂ : (z r₂).2 = 0) :
    derivedHomOp V L' hΔL' k d z = 0 :=
  Prod.ext (derivedHomOp_ge_three_fst V L' hΔL' hk d z)
    (derivedHomOp_snd_eq_zero_of_two_snd_zero V L' hΔL' (by omega) d z hne h₁ h₂)

/-- Evaluation of `derivedHomOp` when only slot `0` has an `L'[1]`-component. -/
theorem derivedHomOp_of_one_left_zero {m : ℕ} (hm : 1 ≤ m) (d : Fin (m + 1) → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a))
    (h0 : (z 0).2 = 0) (hother : ∀ j : Fin m, (z j.succ).1 = 0) :
    (derivedHomOp V L' hΔL' (m + 1) d z).1 = 0 ∧
      ((derivedHomOp V L' hΔL' (m + 1) d z).2 : L) =
        V.proj (iterBracket bracket (z 0).1.1 fun j : Fin m ↦ (z j.succ).2.1) := by
  have hne : ∀ r : Fin (m + 1), r ≠ 0 → (z r).1 = 0 := fun r hr ↦ by
    cases r using Fin.cases with
    | zero => exact absurd rfl hr
    | succ j => exact hother j
  constructor
  · ext
    match m with
    | 0 => omega
    | 1 =>
      have hz1 : (z 1).1 = 0 := hother 0
      rw [(derivedHomOp_two_apply V L' hΔL' d z).1]
      simp [hz1]
    | m' + 2 =>
      rw [derivedHomOp_ge_three_fst (k := m' + 3) V L' hΔL' (Nat.le_add_left 3 m')]
  · rw [derivedHomOp_snd_apply]
    have hd : iterBracket bracket V.delta (fun r ↦ (z r).2.1) = 0 :=
      iterBracket_eq_zero_of_zero V.delta _ 0 (by simp [h0])
    rw [hd, map_zero, zero_add]
    rw [Finset.sum_eq_single (0 : Fin (m + 1)) (fun r _ hr ↦ by
      simp [hne r hr, iterBracket_zero_left]) (by simp)]
    have hiio : Finset.Iio (0 : Fin (m + 1)) = ∅ := by ext s; simp
    have harg : (fun j : Fin m ↦ (z ((0 : Fin (m + 1)).succAbove j)).2.1) =
        fun j ↦ (z j.succ).2.1 := funext fun j ↦
      congrArg (fun r ↦ (z r).2.1) (by rw [Fin.succAbove_zero])
    rw [hiio, Finset.sum_empty, mul_zero, Int.negOnePow_zero, one_smul, harg]

/-- Evaluation of `derivedHomOp` when only slot `1` has an `L'[1]`-component. -/
theorem derivedHomOp_of_one_left_one {m : ℕ} (d : Fin (m + 2) → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a))
    (h1 : (z 1).2 = 0) (h0 : (z 0).1 = 0) (hrest : ∀ j : Fin m, (z j.succ.succ).1 = 0) :
    (derivedHomOp V L' hΔL' (m + 2) d z).1 = 0 ∧
      ((derivedHomOp V L' hΔL' (m + 2) d z).2 : L) =
        (d 1 * d 0).negOnePow •
          V.proj (iterBracket bracket (z 1).1.1
            (Fin.cons (z 0).2.1 fun j : Fin m ↦ (z j.succ.succ).2.1)) := by
  have hne : ∀ r : Fin (m + 2), r ≠ 1 → (z r).1 = 0 := fun r hr ↦ by
    cases r using Fin.cases with
    | zero => exact h0
    | succ r' => cases r' using Fin.cases with
      | zero => exact absurd rfl hr
      | succ j => exact hrest j
  constructor
  · ext
    rcases m with _ | m
    · simp [derivedHomOp_two_apply, h0]
    · simp [derivedHomOp_ge_three_fst]
  · rw [derivedHomOp_snd_apply]
    have hd : iterBracket bracket V.delta (fun r ↦ (z r).2.1) = 0 :=
      iterBracket_eq_zero_of_zero V.delta _ 1 (by simp [h1])
    rw [hd, map_zero, zero_add]
    rw [Finset.sum_eq_single (1 : Fin (m + 2)) (fun r _ hr ↦ by
      simp [hne r hr, iterBracket_zero_left]) (by simp)]
    have hiio : Finset.Iio (1 : Fin (m + 2)) = {0} := by
      ext s; simp only [Finset.mem_Iio, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff,
        Fin.val_zero, Fin.val_one]; omega
    have hsucc : (fun j : Fin (m + 1) ↦ (z ((1 : Fin (m + 2)).succAbove j)).2.1) =
        Fin.cons (z 0).2.1 fun j : Fin m ↦ (z j.succ.succ).2.1 := funext fun j ↦ by
      cases j using Fin.cases with
      | zero => rfl
      | succ j' => rfl
    rw [hiio, Finset.sum_singleton, hsucc]

private lemma derived_jacobiSummand_update_add {n p q : ℕ} (hpq : p + q = n) (d : Fin n → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) (r₀ : Fin n)
    (y₁ y₂ : ↥(L' ⊓ ℒ (d r₀ + 1)) × ↥(ℒ (d r₀) ⊓ V.a)) :
    jacobiSummand
        (fun k ↦ liftMultilinear fun d' ↦
          (DirectSum.lof R ℤ (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a))
            ((∑ r, d' r) + 1)).compMultilinearMap (derivedHomOp V L' hΔL' k d'))
        p q (d ∘ finCongr hpq) (fun r ↦ Function.update z r₀ (y₁ + y₂) (finCongr hpq r)) =
      jacobiSummand
          (fun k ↦ liftMultilinear fun d' ↦
            (DirectSum.lof R ℤ (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a))
              ((∑ r, d' r) + 1)).compMultilinearMap (derivedHomOp V L' hΔL' k d'))
          p q (d ∘ finCongr hpq) (fun r ↦ Function.update z r₀ y₁ (finCongr hpq r)) +
        jacobiSummand
          (fun k ↦ liftMultilinear fun d' ↦
            (DirectSum.lof R ℤ (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a))
              ((∑ r, d' r) + 1)).compMultilinearMap (derivedHomOp V L' hΔL' k d'))
          p q (d ∘ finCongr hpq) (fun r ↦ Function.update z r₀ y₂ (finCongr hpq r)) := by
  classical
  let M : ℤ → Type v := fun i ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)
  let op : ∀ k, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⨁ i, M i) (⨁ i, M i) := fun k ↦
    liftMultilinear fun d' ↦ (DirectSum.lof R ℤ M ((∑ r, d' r) + 1)).compMultilinearMap
      (derivedHomOp V L' hΔL' k d')
  change jacobiSummand op p q (d ∘ finCongr hpq) _ =
    jacobiSummand op p q (d ∘ finCongr hpq) _ + jacobiSummand op p q (d ∘ finCongr hpq) _
  simp only [jacobiSummand_def, Function.comp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← smul_add]; congr 1
  let u := σ.symm ((finCongr hpq).symm r₀)
  have hupd : ∀ (a : Fin n) (ha : a = r₀) (v : M (d r₀)),
      DirectSum.of M (d a) (Function.update z r₀ v a) = DirectSum.of M (d r₀) v := by
    intro a ha v; subst ha; simp
  refine Fin.addCases (motive := fun u₀ ↦ u₀ = u → _) (fun a₀ ha₀ ↦ ?_) (fun b₀ hb₀ ↦ ?_) u rfl
  · have heq0 : finCongr hpq (σ (Fin.castAdd q a₀)) = r₀ := by rw [ha₀]; simp [u]
    have hleft : ∀ y : M (d r₀),
        (fun r : Fin p ↦ DirectSum.of M (d (finCongr hpq (σ (Fin.castAdd q r))))
          (Function.update z r₀ y (finCongr hpq (σ (Fin.castAdd q r))))) =
        Function.update (fun r ↦ DirectSum.of M _ (z (finCongr hpq (σ (Fin.castAdd q r))))) a₀
          (DirectSum.of M (d r₀) y) := by
      intro y; funext r; by_cases hr : r = a₀
      · subst hr; rw [Function.update_self, hupd _ heq0]
      · have hne : finCongr hpq (σ (Fin.castAdd q r)) ≠ r₀ := by
          intro h; apply hr
          have h1 := congrArg (σ.symm ∘ (finCongr hpq).symm) h
          simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
          have h2 := congrArg Fin.val (h1.trans ha₀.symm)
          simp only [Fin.val_castAdd] at h2
          exact Fin.ext h2
        rw [Function.update_of_ne hr, Function.update_of_ne hne]
    have hright : ∀ y : M (d r₀),
        (fun s : Fin q ↦ DirectSum.of M (d (finCongr hpq (σ (Fin.natAdd p s))))
          (Function.update z r₀ y (finCongr hpq (σ (Fin.natAdd p s))))) =
        fun s : Fin q ↦ DirectSum.of M (d (finCongr hpq (σ (Fin.natAdd p s))))
          (z (finCongr hpq (σ (Fin.natAdd p s)))) := by
      intro y; funext s
      have hne : finCongr hpq (σ (Fin.natAdd p s)) ≠ r₀ := by
        intro h
        have h1 := congrArg (σ.symm ∘ (finCongr hpq).symm) h
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
        have h2 := congrArg Fin.val (h1.trans ha₀.symm)
        simp only [Fin.val_natAdd, Fin.val_castAdd] at h2
        have := a₀.isLt; omega
      rw [Function.update_of_ne hne]
    rw [hleft (y₁ + y₂), hleft y₁, hleft y₂, hright (y₁ + y₂), hright y₁, hright y₂,
      ← DirectSum.lof_eq_of R ℤ M (d r₀), map_add, DirectSum.lof_eq_of, (op p).map_update_add]
    let tail := fun s : Fin q ↦ DirectSum.of M (d (finCongr hpq (σ (Fin.natAdd p s))))
      (z (finCongr hpq (σ (Fin.natAdd p s))))
    let w₁ := (op p).toFun (Function.update (fun r ↦ DirectSum.of M _
      (z (finCongr hpq (σ (Fin.castAdd q r))))) a₀ (DirectSum.of M (d r₀) y₁))
    let w₂ := (op p).toFun (Function.update (fun r ↦ DirectSum.of M _
      (z (finCongr hpq (σ (Fin.castAdd q r))))) a₀ (DirectSum.of M (d r₀) y₂))
    have hcons : ∀ w₀ : ⨁ i, M i,
        Fin.cons w₀ tail =
          Function.update (Fin.cons (α := fun _ : Fin (q + 1) ↦ ⨁ i, M i) 0 tail) 0 w₀ :=
      fun w₀ ↦ funext fun i ↦ by cases i using Fin.cases <;> simp [Fin.succ_ne_zero]
    change op (q + 1) (Fin.cons (w₁ + w₂) tail) =
      op (q + 1) (Fin.cons w₁ tail) + op (q + 1) (Fin.cons w₂ tail)
    rw [hcons (w₁ + w₂), hcons w₁, hcons w₂, (op (q + 1)).map_update_add]
  · have heq0 : finCongr hpq (σ (Fin.natAdd p b₀)) = r₀ := by rw [hb₀]; simp [u]
    have hleft : ∀ y : M (d r₀),
        (fun r : Fin p ↦ DirectSum.of M (d (finCongr hpq (σ (Fin.castAdd q r))))
          (Function.update z r₀ y (finCongr hpq (σ (Fin.castAdd q r))))) =
        fun r : Fin p ↦ DirectSum.of M (d (finCongr hpq (σ (Fin.castAdd q r))))
          (z (finCongr hpq (σ (Fin.castAdd q r)))) := by
      intro y; funext r
      have hne : finCongr hpq (σ (Fin.castAdd q r)) ≠ r₀ := by
        intro h
        have h1 := congrArg (σ.symm ∘ (finCongr hpq).symm) h
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
        have h2 := congrArg Fin.val (h1.trans hb₀.symm)
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h2
        have := r.isLt; omega
      rw [Function.update_of_ne hne]
    have hright : ∀ y : M (d r₀),
        Fin.cons (op p fun r ↦ DirectSum.of M _ (z (finCongr hpq (σ (Fin.castAdd q r)))))
          (fun s : Fin q ↦ DirectSum.of M (d (finCongr hpq (σ (Fin.natAdd p s))))
            (Function.update z r₀ y (finCongr hpq (σ (Fin.natAdd p s))))) =
        Function.update
          (Fin.cons (α := fun _ : Fin (q + 1) ↦ ⨁ i, M i)
            (op p fun r ↦ DirectSum.of M _ (z (finCongr hpq (σ (Fin.castAdd q r)))))
            (fun s : Fin q ↦ DirectSum.of M _ (z (finCongr hpq (σ (Fin.natAdd p s))))))
          b₀.succ (DirectSum.of M (d r₀) y) := by
      intro y; funext s; cases s using Fin.cases with
      | zero => rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero b₀).symm, Fin.cons_zero]
      | succ s' =>
        by_cases hs : s' = b₀
        · subst hs; rw [Fin.cons_succ, Function.update_self, hupd _ heq0]
        · have hne : finCongr hpq (σ (Fin.natAdd p s')) ≠ r₀ := by
            intro h; apply hs
            have h1 := congrArg (σ.symm ∘ (finCongr hpq).symm) h
            simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
            have h2 := congrArg Fin.val (h1.trans hb₀.symm)
            simp only [Fin.val_natAdd] at h2
            exact Fin.ext (by omega)
          rw [Fin.cons_succ, Function.update_of_ne hne,
            Function.update_of_ne (Fin.succ_inj.ne.mpr hs), Fin.cons_succ]
    rw [hleft (y₁ + y₂), hleft y₁, hleft y₂, hright (y₁ + y₂), hright y₁, hright y₂,
      ← DirectSum.lof_eq_of R ℤ M (d r₀), map_add]
    simp only [DirectSum.lof_eq_of]
    rw [(op (q + 1)).map_update_add]

private lemma derived_jacobiSummand_update_smul {n p q : ℕ} (hpq : p + q = n) (d : Fin n → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) (r₀ : Fin n) (c : R)
    (y : ↥(L' ⊓ ℒ (d r₀ + 1)) × ↥(ℒ (d r₀) ⊓ V.a)) :
    jacobiSummand
        (fun k ↦ liftMultilinear fun d' ↦
          (DirectSum.lof R ℤ (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a))
            ((∑ r, d' r) + 1)).compMultilinearMap (derivedHomOp V L' hΔL' k d'))
        p q (d ∘ finCongr hpq) (fun r ↦ Function.update z r₀ (c • y) (finCongr hpq r)) =
      c • jacobiSummand
          (fun k ↦ liftMultilinear fun d' ↦
            (DirectSum.lof R ℤ (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a))
              ((∑ r, d' r) + 1)).compMultilinearMap (derivedHomOp V L' hΔL' k d'))
          p q (d ∘ finCongr hpq) (fun r ↦ Function.update z r₀ y (finCongr hpq r)) := by
  classical
  let M : ℤ → Type v := fun i ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)
  let op : ∀ k, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⨁ i, M i) (⨁ i, M i) := fun k ↦
    liftMultilinear fun d' ↦ (DirectSum.lof R ℤ M ((∑ r, d' r) + 1)).compMultilinearMap
      (derivedHomOp V L' hΔL' k d')
  change jacobiSummand op p q (d ∘ finCongr hpq) _ =
    c • jacobiSummand op p q (d ∘ finCongr hpq) _
  simp only [jacobiSummand_def, Function.comp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smul_comm]; congr 1
  let u := σ.symm ((finCongr hpq).symm r₀)
  have hupd : ∀ (a : Fin n) (ha : a = r₀) (v : M (d r₀)),
      DirectSum.of M (d a) (Function.update z r₀ v a) = DirectSum.of M (d r₀) v := by
    intro a ha v; subst ha; simp
  refine Fin.addCases (motive := fun u₀ ↦ u₀ = u → _) (fun a₀ ha₀ ↦ ?_) (fun b₀ hb₀ ↦ ?_) u rfl
  · have heq0 : finCongr hpq (σ (Fin.castAdd q a₀)) = r₀ := by rw [ha₀]; simp [u]
    have hleft : ∀ v : M (d r₀),
        (fun r : Fin p ↦ DirectSum.of M (d (finCongr hpq (σ (Fin.castAdd q r))))
          (Function.update z r₀ v (finCongr hpq (σ (Fin.castAdd q r))))) =
        Function.update (fun r ↦ DirectSum.of M _ (z (finCongr hpq (σ (Fin.castAdd q r))))) a₀
          (DirectSum.of M (d r₀) v) := by
      intro v; funext r; by_cases hr : r = a₀
      · subst hr; rw [Function.update_self, hupd _ heq0]
      · have hne : finCongr hpq (σ (Fin.castAdd q r)) ≠ r₀ := by
          intro h; apply hr
          have h1 := congrArg (σ.symm ∘ (finCongr hpq).symm) h
          simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
          have h2 := congrArg Fin.val (h1.trans ha₀.symm)
          simp only [Fin.val_castAdd] at h2
          exact Fin.ext h2
        rw [Function.update_of_ne hr, Function.update_of_ne hne]
    have hright : ∀ v : M (d r₀),
        (fun s : Fin q ↦ DirectSum.of M (d (finCongr hpq (σ (Fin.natAdd p s))))
          (Function.update z r₀ v (finCongr hpq (σ (Fin.natAdd p s))))) =
        fun s : Fin q ↦ DirectSum.of M (d (finCongr hpq (σ (Fin.natAdd p s))))
          (z (finCongr hpq (σ (Fin.natAdd p s)))) := by
      intro v; funext s
      have hne : finCongr hpq (σ (Fin.natAdd p s)) ≠ r₀ := by
        intro h
        have h1 := congrArg (σ.symm ∘ (finCongr hpq).symm) h
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
        have h2 := congrArg Fin.val (h1.trans ha₀.symm)
        simp only [Fin.val_natAdd, Fin.val_castAdd] at h2
        have := a₀.isLt; omega
      rw [Function.update_of_ne hne]
    rw [hleft (c • y), hleft y, hright (c • y), hright y,
      ← DirectSum.lof_eq_of R ℤ M (d r₀), map_smul, DirectSum.lof_eq_of, (op p).map_update_smul]
    let tail := fun s : Fin q ↦ DirectSum.of M (d (finCongr hpq (σ (Fin.natAdd p s))))
      (z (finCongr hpq (σ (Fin.natAdd p s))))
    let w := (op p).toFun (Function.update (fun r ↦ DirectSum.of M _
      (z (finCongr hpq (σ (Fin.castAdd q r))))) a₀ (DirectSum.of M (d r₀) y))
    have hcons : ∀ w₀ : ⨁ i, M i,
        Fin.cons w₀ tail =
          Function.update (Fin.cons (α := fun _ : Fin (q + 1) ↦ ⨁ i, M i) 0 tail) 0 w₀ :=
      fun w₀ ↦ funext fun i ↦ by cases i using Fin.cases <;> simp [Fin.succ_ne_zero]
    change op (q + 1) (Fin.cons (c • w) tail) = c • op (q + 1) (Fin.cons w tail)
    rw [hcons (c • w), hcons w, (op (q + 1)).map_update_smul, RingHom.id_apply]
  · have heq0 : finCongr hpq (σ (Fin.natAdd p b₀)) = r₀ := by rw [hb₀]; simp [u]
    have hleft : ∀ v : M (d r₀),
        (fun r : Fin p ↦ DirectSum.of M (d (finCongr hpq (σ (Fin.castAdd q r))))
          (Function.update z r₀ v (finCongr hpq (σ (Fin.castAdd q r))))) =
        fun r : Fin p ↦ DirectSum.of M (d (finCongr hpq (σ (Fin.castAdd q r))))
          (z (finCongr hpq (σ (Fin.castAdd q r)))) := by
      intro v; funext r
      have hne : finCongr hpq (σ (Fin.castAdd q r)) ≠ r₀ := by
        intro h
        have h1 := congrArg (σ.symm ∘ (finCongr hpq).symm) h
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
        have h2 := congrArg Fin.val (h1.trans hb₀.symm)
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h2
        have := r.isLt; omega
      rw [Function.update_of_ne hne]
    have hright : ∀ v : M (d r₀),
        Fin.cons (op p fun r ↦ DirectSum.of M _ (z (finCongr hpq (σ (Fin.castAdd q r)))))
          (fun s : Fin q ↦ DirectSum.of M (d (finCongr hpq (σ (Fin.natAdd p s))))
            (Function.update z r₀ v (finCongr hpq (σ (Fin.natAdd p s))))) =
        Function.update
          (Fin.cons (α := fun _ : Fin (q + 1) ↦ ⨁ i, M i)
            (op p fun r ↦ DirectSum.of M _ (z (finCongr hpq (σ (Fin.castAdd q r)))))
            (fun s : Fin q ↦ DirectSum.of M _ (z (finCongr hpq (σ (Fin.natAdd p s))))))
          b₀.succ (DirectSum.of M (d r₀) v) := by
      intro v; funext s; cases s using Fin.cases with
      | zero => rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero b₀).symm, Fin.cons_zero]
      | succ s' =>
        by_cases hs : s' = b₀
        · subst hs; rw [Fin.cons_succ, Function.update_self, hupd _ heq0]
        · have hne : finCongr hpq (σ (Fin.natAdd p s')) ≠ r₀ := by
            intro h; apply hs
            have h1 := congrArg (σ.symm ∘ (finCongr hpq).symm) h
            simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
            have h2 := congrArg Fin.val (h1.trans hb₀.symm)
            simp only [Fin.val_natAdd] at h2
            exact Fin.ext (by omega)
          rw [Fin.cons_succ, Function.update_of_ne hne,
            Function.update_of_ne (Fin.succ_inj.ne.mpr hs), Fin.cons_succ]
    rw [hleft (c • y), hleft y, hright (c • y), hright y,
      ← DirectSum.lof_eq_of R ℤ M (d r₀), map_smul]
    simp only [DirectSum.lof_eq_of]
    rw [(op (q + 1)).map_update_smul, RingHom.id_apply]

/-- Multilinearized higher Jacobi sum for `derivedHomOp` on homogeneous inputs. -/
def derivedJacobiSumMultilinear (n : ℕ) (d : Fin n → ℤ) :
    MultilinearMap (RingHom.id R) (fun r : Fin n ↦ ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a))
      (⨁ i : ℤ, ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) where
  toFun z := ∑ i ∈ (Finset.Icc 1 n).attach,
    jacobiSummand
      (fun k ↦ liftMultilinear fun d' ↦
        (DirectSum.lof R ℤ (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a))
          ((∑ r, d' r) + 1)).compMultilinearMap (derivedHomOp V L' hΔL' k d'))
      i.1 (n - i.1) (d ∘ finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2))
      (fun r ↦ z (finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2) r))
  map_update_add' {inst} z r₀ y₁ y₂ := by
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      derived_jacobiSummand_update_add V L' hΔL'
        (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2) d z r₀ y₁ y₂
  map_update_smul' {inst} z r₀ c y := by
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      derived_jacobiSummand_update_smul V L' hΔL'
        (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2) d z r₀ c y


/-- Evaluation of `derivedJacobiSumMultilinear` as the sum of `jacobiSummand`s. -/
theorem derivedJacobiSumMultilinear_apply (n : ℕ) (d : Fin n → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) :
    derivedJacobiSumMultilinear V L' hΔL' n d z = ∑ i ∈ (Finset.Icc 1 n).attach,
      jacobiSummand
        (fun k ↦ liftMultilinear fun d' ↦
          (DirectSum.lof R ℤ (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a))
            ((∑ r, d' r) + 1)).compMultilinearMap (derivedHomOp V L' hΔL' k d'))
        i.1 (n - i.1) (d ∘ finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2))
        (fun r ↦ z (finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2) r)) := by rfl

/-- Congruence of `derivedJacobiSumMultilinear` across equal arities. -/
theorem derivedJacobiSumMultilinear_congr {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {d₁ : Fin n₁ → ℤ} {d₂ : Fin n₂ → ℤ} (hd : ∀ r, d₁ r = d₂ (finCongr hn r))
    {z₁ : ∀ r, ↥(L' ⊓ ℒ (d₁ r + 1)) × ↥(ℒ (d₁ r) ⊓ V.a)}
    {z₂ : ∀ r, ↥(L' ⊓ ℒ (d₂ r + 1)) × ↥(ℒ (d₂ r) ⊓ V.a)}
    (hz : ∀ r, (z₁ r).1.1 = (z₂ (finCongr hn r)).1.1 ∧
      (z₁ r).2.1 = (z₂ (finCongr hn r)).2.1) :
    derivedJacobiSumMultilinear V L' hΔL' n₁ d₁ z₁ =
      derivedJacobiSumMultilinear V L' hΔL' n₂ d₂ z₂ := by
  subst hn
  have hd' : d₁ = d₂ := funext hd
  subst hd'
  have hz' : z₁ = z₂ := funext fun r ↦
    Prod.ext (Subtype.ext (hz r).1) (Subtype.ext (hz r).2)
  subst hz'; rfl

end DerivedHomOp

end LInfinity
