module

public import PaperLib.Dynamics.Topological.Odometer.Multiplicity

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Coprime Product Splitting, Finitary Canonical Forms, and Column Periodicity of Odometers

This module builds on the Downarowicz isomorphism and Buescu--Stewart multiplicity classification in
`PaperLib.Dynamics.Topological.Odometer.Multiplicity` to establish three structural results for
$S$-adic odometers:

1. **Coprime product splitting (`PaperLib.Dynamics.Odometer`, `PaperLib.Dynamics.InvLimOdometer`)**:
   pointwise multiplication `Odometer.mulBaseSeq`, the levelwise Chinese Remainder Theorem
   continuous additive group isomorphism `InvLimOdometer.crtSplitEquiv` between
   `InvLimOdometer (mulBaseSeq a b)` and `InvLimOdometer a × InvLimOdometer b` under levelwise
   coprime partial products, and topological conjugacy splittings for general coprime products,
   constant bases `constBaseSeq (m * n)`, and mixed-prefix bases `consBaseSeq s₀ (m * n)`.
2. **Finitary odometer canonical form
   (`PaperLib.Dynamics.Odometer.finitary_odometer_canonical_form`)**:
   every finitary $S$-adic odometer is topologically conjugate either to the squarefree $n$-adic
   odometer `constBaseSeq n` or to `consBaseSeq m n` with `2 ≤ m` and `m.Coprime n`, where
   `n = infinitePrimeDivisorsProd s`.
3. **Space-time column periodicity and conjugacy transfer**: exact digit formulas and least
   positive periods `partialProd s (k + 1)` for every odometer digit column
   `j ↦ ((addOne s)^[j] z).digits k`, uniform local constancy and minimal-period divisibility for
   discrete-valued observables under topological conjugacies, and the prime-divisor
   characterization `p ∈ primeDivisorsOfSeq s ↔ ∃ i, p ∣ columnMinimalPeriod T x.1 i`
   on closed invariant subsets of discrete product spaces.

## Main definitions

- `PaperLib.Dynamics.Odometer.mulBaseSeq`: pointwise base-sequence products.
- `PaperLib.Dynamics.InvLimOdometer.crtSplitEquiv`: levelwise Chinese Remainder Theorem splitting.

## Main results

- `PaperLib.Dynamics.InvLimOdometer.isTopologicalConjugacy_crtSplitEquiv`,
  `PaperLib.Dynamics.InvLimOdometer.isTopologicallyConjugate_addOne_mulBaseSeq_of_coprime`,
  `PaperLib.Dynamics.Odometer.isTopologicallyConjugate_addOne_mulBaseSeq_of_coprime`,
  `PaperLib.Dynamics.Odometer.isTopologicallyConjugate_addOne_constBaseSeq_mul_of_coprime`,
  `PaperLib.Dynamics.Odometer.isTopologicallyConjugate_addOne_consBaseSeq_mul_of_coprime`:
  levelwise CRT splitting and coprime product conjugacies.
- `PaperLib.Dynamics.Odometer.finitary_odometer_canonical_form`: canonical form theorem for
  finitary odometers.
- `PaperLib.Dynamics.Odometer.addOne_iterate_digits`,
  `PaperLib.Dynamics.Odometer.hasLeastPeriod_addOne_digits`,
  `PaperLib.Dynamics.Odometer.seqMinimalPeriod_addOne_digits`,
  `PaperLib.Dynamics.Odometer.mem_primeDivisorsOfSeq_iff_dvd_seqMinimalPeriod_digits`,
  `PaperLib.Dynamics.Odometer.exists_periodic_partialProd_of_isTopologicalConjugacy`,
  `PaperLib.Dynamics.Odometer.columnMinimalPeriod_pos_of_isTopologicalConjugacy`,
  `Odometer.mem_primeDivisorsOfSeq_iff_dvd_columnMinimalPeriod_of_isTopologicalConjugacy`:
  column periodicity and prime-divisor transfer across topological conjugacies.

## References

- Tomasz Downarowicz, *Survey of odometers and Toeplitz flows*, Algebraic and Topological Dynamics,
  Contemp. Math. **385**, Amer. Math. Soc. (2005), 7–37, DOI `10.1090/conm/385/07188`.
- Jorge Buescu and Ian Stewart, *Liapunov stability and adding machines*, Ergodic Theory Dynam.
  Systems **15** (1995), 271–290, DOI `10.1017/S0143385700008373`.
-/

public section

open Set Function
open _root_.Dynamics
open scoped Topology BigOperators

namespace PaperLib.Dynamics

/-! ### Section 1: Coprime Product Splitting -/

section CoprimeSplitting

namespace Odometer

/-- Pointwise product $k \mapsto a_k b_k$ of two odometer base sequences. -/
@[expose]
def mulBaseSeq (a b : ℕ → ℕ) (k : ℕ) : ℕ := a k * b k

/-- Definitional unfolding of `Odometer.mulBaseSeq`. -/
theorem mulBaseSeq_def (a b : ℕ → ℕ) : mulBaseSeq a b = fun k ↦ a k * b k := rfl

@[simp, grind =]
theorem mulBaseSeq_apply (a b : ℕ → ℕ) (k : ℕ) : mulBaseSeq a b k = a k * b k := rfl

/-- The pointwise product of two odometer base sequences is an odometer base sequence. -/
theorem IsBaseSeq.mul {a b : ℕ → ℕ} (ha : IsBaseSeq a) (hb : IsBaseSeq b) :
    IsBaseSeq (mulBaseSeq a b) := fun k ↦ by
  have ha' := ha k
  have hb' := hb k
  rw [mulBaseSeq_apply]
  nlinarith

/-- Partial products of `mulBaseSeq a b` factor as products of the partial products of `a` and
`b`. -/
theorem partialProd_mulBaseSeq (a b : ℕ → ℕ) (k : ℕ) :
    partialProd (mulBaseSeq a b) k = partialProd a k * partialProd b k := by
  rw [partialProd_def, partialProd_def, partialProd_def, ← Finset.prod_mul_distrib]
  rfl

/-- Left partial product divisibility `partialProd a k ∣ partialProd (mulBaseSeq a b) k`. -/
theorem partialProd_dvd_partialProd_mulBaseSeq_left (a b : ℕ → ℕ) (k : ℕ) :
    partialProd a k ∣ partialProd (mulBaseSeq a b) k :=
  (partialProd_mulBaseSeq a b k).symm ▸ dvd_mul_right _ _

/-- Right partial product divisibility `partialProd b k ∣ partialProd (mulBaseSeq a b) k`. -/
theorem partialProd_dvd_partialProd_mulBaseSeq_right (a b : ℕ → ℕ) (k : ℕ) :
    partialProd b k ∣ partialProd (mulBaseSeq a b) k :=
  (partialProd_mulBaseSeq a b k).symm ▸ dvd_mul_left _ _

/-- Pointwise multiplication of constant base sequences yields `constBaseSeq (m * n)`. -/
theorem mulBaseSeq_constBaseSeq (m n : ℕ) :
    mulBaseSeq (constBaseSeq m) (constBaseSeq n) = constBaseSeq (m * n) := by
  ext; simp

/-- Pointwise multiplication of `consBaseSeq s₀ m` and `consBaseSeq 1 n` yields
`consBaseSeq s₀ (m * n)`. -/
theorem mulBaseSeq_consBaseSeq_consBaseSeq_one (s₀ m n : ℕ) :
    mulBaseSeq (consBaseSeq s₀ m) (consBaseSeq 1 n) = consBaseSeq s₀ (m * n) := by
  ext (_ | _) <;> simp

end Odometer

namespace InvLimOdometer

private lemma crtSplit_proj_compat {s c : ℕ → ℕ}
    (h : ∀ k, Odometer.partialProd c k ∣ Odometer.partialProd s k) (y : InvLimOdometer s) :
    IsInvLimCompatible c fun k ↦
      ZMod.castHom (h k) (ZMod (Odometer.partialProd c k))
        ((y : ∀ j, ZMod (Odometer.partialProd s j)) k) := by
  rw [isInvLimCompatible_iff]
  intro k
  have hcomp := DFunLike.congr_fun
    (RingHom.ext_zmod
      ((ZMod.castHom (Odometer.partialProd_dvd_succ c k)
        (ZMod (Odometer.partialProd c k))).comp
        (ZMod.castHom (h (k + 1)) (ZMod (Odometer.partialProd c (k + 1)))))
      ((ZMod.castHom (h k) (ZMod (Odometer.partialProd c k))).comp
        (ZMod.castHom (Odometer.partialProd_dvd_succ s k) (ZMod (Odometer.partialProd s k)))))
    ((y : ∀ j, ZMod (Odometer.partialProd s j)) (k + 1))
  simp only [RingHom.comp_apply] at hcomp
  rw [hcomp, (mem_invLimOdometerSubgroup_iff.mp y.2) k]

private lemma crtSplit_invFun_compat {a b : ℕ → ℕ}
    (hcop : ∀ k, (Odometer.partialProd a k).Coprime (Odometer.partialProd b k))
    (p : InvLimOdometer a × InvLimOdometer b) :
    IsInvLimCompatible (Odometer.mulBaseSeq a b) fun k ↦
      ZMod.castHom (Odometer.partialProd_mulBaseSeq a b k).dvd
        (ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) k))
        ((ZMod.chineseRemainder (hcop k)).symm
          ((p.1 : ∀ j, ZMod (Odometer.partialProd a j)) k,
           (p.2 : ∀ j, ZMod (Odometer.partialProd b j)) k)) := by
  rw [isInvLimCompatible_iff]
  intro k
  let φ : ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) k) →+*
      ZMod (Odometer.partialProd a k * Odometer.partialProd b k) :=
    ZMod.castHom (Odometer.partialProd_mulBaseSeq a b k).symm.dvd _
  let ψ : ZMod (Odometer.partialProd a k * Odometer.partialProd b k) →+*
      ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) k) :=
    ZMod.castHom (Odometer.partialProd_mulBaseSeq a b k).dvd _
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have h1 := DFunLike.congr_fun (RingHom.ext_zmod (ψ.comp φ) (RingHom.id _)) x
    have h2 := DFunLike.congr_fun (RingHom.ext_zmod (ψ.comp φ) (RingHom.id _)) y
    simp only [RingHom.comp_apply, RingHom.id_apply] at h1 h2
    rw [← h1, hxy, h2]
  apply hφ_inj
  apply (ZMod.chineseRemainder (hcop k)).injective
  let x₁ := (ZMod.chineseRemainder (hcop (k + 1))).symm
    ((p.1 : ∀ j, ZMod (Odometer.partialProd a j)) (k + 1),
     (p.2 : ∀ j, ZMod (Odometer.partialProd b j)) (k + 1))
  let x₀ := (ZMod.chineseRemainder (hcop k)).symm
    ((p.1 : ∀ j, ZMod (Odometer.partialProd a j)) k,
     (p.2 : ∀ j, ZMod (Odometer.partialProd b j)) k)
  have hψφ : φ (ψ x₀) = x₀ :=
    DFunLike.congr_fun (RingHom.ext_zmod (φ.comp ψ) (RingHom.id _)) x₀
  rw [hψφ, RingEquiv.apply_symm_apply]
  let f : ZMod (Odometer.partialProd a (k + 1) * Odometer.partialProd b (k + 1)) →+*
      ZMod (Odometer.partialProd a k) × ZMod (Odometer.partialProd b k) :=
    (ZMod.chineseRemainder (hcop k)).toRingHom.comp
      (φ.comp
        ((ZMod.castHom (Odometer.partialProd_dvd_succ (Odometer.mulBaseSeq a b) k)
          (ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) k))).comp
          (ZMod.castHom (Odometer.partialProd_mulBaseSeq a b (k + 1)).dvd
            (ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) (k + 1))))))
  change f x₁ = _
  apply Prod.ext
  · have hf1 := DFunLike.congr_fun
      (RingHom.ext_zmod ((RingHom.fst _ _).comp f)
        ((ZMod.castHom (Odometer.partialProd_dvd_succ a k) (ZMod (Odometer.partialProd a k))).comp
          ((RingHom.fst _ _).comp (ZMod.chineseRemainder (hcop (k + 1))).toRingHom)))
      x₁
    simp only [RingHom.comp_apply, RingHom.coe_fst, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, x₁, RingEquiv.apply_symm_apply] at hf1
    exact hf1.trans ((mem_invLimOdometerSubgroup_iff.mp p.1.2) k)
  · have hf2 := DFunLike.congr_fun
      (RingHom.ext_zmod ((RingHom.snd _ _).comp f)
        ((ZMod.castHom (Odometer.partialProd_dvd_succ b k) (ZMod (Odometer.partialProd b k))).comp
          ((RingHom.snd _ _).comp (ZMod.chineseRemainder (hcop (k + 1))).toRingHom)))
      x₁
    simp only [RingHom.comp_apply, RingHom.coe_snd, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, x₁, RingEquiv.apply_symm_apply] at hf2
    exact hf2.trans ((mem_invLimOdometerSubgroup_iff.mp p.2.2) k)

/-- Levelwise Chinese Remainder Theorem continuous additive group isomorphism
`InvLimOdometer (mulBaseSeq a b) ≃ₜ+ InvLimOdometer a × InvLimOdometer b` whenever the partial
products `partialProd a k` and `partialProd b k` are pairwise coprime at every level `k`. -/
@[expose]
def crtSplitEquiv {a b : ℕ → ℕ}
    (hcop : ∀ k, (Odometer.partialProd a k).Coprime (Odometer.partialProd b k)) :
    InvLimOdometer (Odometer.mulBaseSeq a b) ≃ₜ+ InvLimOdometer a × InvLimOdometer b where
  toFun y :=
    (⟨fun k ↦ ZMod.castHom (Odometer.partialProd_dvd_partialProd_mulBaseSeq_left a b k)
        (ZMod (Odometer.partialProd a k))
        ((y : ∀ j, ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) j)) k),
      by
        exact crtSplit_proj_compat
          (Odometer.partialProd_dvd_partialProd_mulBaseSeq_left a b) y⟩,
     ⟨fun k ↦ ZMod.castHom (Odometer.partialProd_dvd_partialProd_mulBaseSeq_right a b k)
        (ZMod (Odometer.partialProd b k))
        ((y : ∀ j, ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) j)) k),
      by
        exact crtSplit_proj_compat
          (Odometer.partialProd_dvd_partialProd_mulBaseSeq_right a b) y⟩)
  invFun p :=
    ⟨fun k ↦ ZMod.castHom (Odometer.partialProd_mulBaseSeq a b k).dvd
        (ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) k))
        ((ZMod.chineseRemainder (hcop k)).symm
          ((p.1 : ∀ j, ZMod (Odometer.partialProd a j)) k,
           (p.2 : ∀ j, ZMod (Odometer.partialProd b j)) k)),
      by exact crtSplit_invFun_compat hcop p⟩
  left_inv y := by
    ext k
    let φ : ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) k) →+*
        ZMod (Odometer.partialProd a k * Odometer.partialProd b k) :=
      ZMod.castHom (Odometer.partialProd_mulBaseSeq a b k).symm.dvd _
    let ψ : ZMod (Odometer.partialProd a k * Odometer.partialProd b k) →+*
        ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) k) :=
      ZMod.castHom (Odometer.partialProd_mulBaseSeq a b k).dvd _
    let yk := (y : ∀ j, ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) j)) k
    have hpair :
        (ZMod.castHom (Odometer.partialProd_dvd_partialProd_mulBaseSeq_left a b k)
          (ZMod (Odometer.partialProd a k)) yk,
         ZMod.castHom (Odometer.partialProd_dvd_partialProd_mulBaseSeq_right a b k)
          (ZMod (Odometer.partialProd b k)) yk) =
        ZMod.chineseRemainder (hcop k) (φ yk) := Prod.ext
      (DFunLike.congr_fun (RingHom.ext_zmod
        (ZMod.castHom _ _)
        ((RingHom.fst _ _).comp ((ZMod.chineseRemainder (hcop k)).toRingHom.comp φ))) yk)
      (DFunLike.congr_fun (RingHom.ext_zmod
        (ZMod.castHom _ _)
        ((RingHom.snd _ _).comp ((ZMod.chineseRemainder (hcop k)).toRingHom.comp φ))) yk)
    change ψ ((ZMod.chineseRemainder (hcop k)).symm _) = yk
    rw [hpair, RingEquiv.symm_apply_apply]
    exact DFunLike.congr_fun (RingHom.ext_zmod (ψ.comp φ) (RingHom.id _)) yk
  right_inv p := by
    apply Prod.ext <;> ext k
    · let ψ : ZMod (Odometer.partialProd a k * Odometer.partialProd b k) →+*
          ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) k) :=
        ZMod.castHom (Odometer.partialProd_mulBaseSeq a b k).dvd _
      let xk := (ZMod.chineseRemainder (hcop k)).symm
        ((p.1 : ∀ j, ZMod (Odometer.partialProd a j)) k,
         (p.2 : ∀ j, ZMod (Odometer.partialProd b j)) k)
      have h1 := DFunLike.congr_fun (RingHom.ext_zmod
        ((ZMod.castHom (Odometer.partialProd_dvd_partialProd_mulBaseSeq_left a b k)
          (ZMod (Odometer.partialProd a k))).comp ψ)
        ((RingHom.fst _ _).comp (ZMod.chineseRemainder (hcop k)).toRingHom)) xk
      simp only [RingHom.comp_apply, RingHom.coe_fst, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, xk, RingEquiv.apply_symm_apply] at h1
      exact h1
    · let ψ : ZMod (Odometer.partialProd a k * Odometer.partialProd b k) →+*
          ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) k) :=
        ZMod.castHom (Odometer.partialProd_mulBaseSeq a b k).dvd _
      let xk := (ZMod.chineseRemainder (hcop k)).symm
        ((p.1 : ∀ j, ZMod (Odometer.partialProd a j)) k,
         (p.2 : ∀ j, ZMod (Odometer.partialProd b j)) k)
      have h2 := DFunLike.congr_fun (RingHom.ext_zmod
        ((ZMod.castHom (Odometer.partialProd_dvd_partialProd_mulBaseSeq_right a b k)
          (ZMod (Odometer.partialProd b k))).comp ψ)
        ((RingHom.snd _ _).comp (ZMod.chineseRemainder (hcop k)).toRingHom)) xk
      simp only [RingHom.comp_apply, RingHom.coe_snd, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, xk, RingEquiv.apply_symm_apply] at h2
      exact h2
  map_add' _ _ := by
    apply Prod.ext <;> (ext k; exact map_add _ _ _)
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_ <;>
      exact Continuous.subtype_mk (continuous_pi fun k ↦
        continuous_of_discreteTopology.comp
          ((continuous_apply k).comp continuous_subtype_val)) _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
    have hc1 : Continuous fun p : InvLimOdometer a × InvLimOdometer b ↦
        (p.1 : ∀ j, ZMod (Odometer.partialProd a j)) k :=
      (continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)
    have hc2 : Continuous fun p : InvLimOdometer a × InvLimOdometer b ↦
        (p.2 : ∀ j, ZMod (Odometer.partialProd b j)) k :=
      (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
    exact (continuous_of_discreteTopology
      (f := fun q : ZMod (Odometer.partialProd a k) × ZMod (Odometer.partialProd b k) ↦
        ZMod.castHom (Odometer.partialProd_mulBaseSeq a b k).dvd
          (ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) k))
          ((ZMod.chineseRemainder (hcop k)).symm q))).comp (hc1.prodMk hc2)

@[simp, grind =]
theorem coe_crtSplitEquiv_apply_fst {a b : ℕ → ℕ}
    (hcop : ∀ k, (Odometer.partialProd a k).Coprime (Odometer.partialProd b k))
    (y : InvLimOdometer (Odometer.mulBaseSeq a b)) (k : ℕ) :
    ((crtSplitEquiv hcop y).1 : ∀ j, ZMod (Odometer.partialProd a j)) k =
      ZMod.castHom (Odometer.partialProd_dvd_partialProd_mulBaseSeq_left a b k)
        (ZMod (Odometer.partialProd a k))
        ((y : ∀ j, ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) j)) k) := rfl

@[simp, grind =]
theorem coe_crtSplitEquiv_apply_snd {a b : ℕ → ℕ}
    (hcop : ∀ k, (Odometer.partialProd a k).Coprime (Odometer.partialProd b k))
    (y : InvLimOdometer (Odometer.mulBaseSeq a b)) (k : ℕ) :
    ((crtSplitEquiv hcop y).2 : ∀ j, ZMod (Odometer.partialProd b j)) k =
      ZMod.castHom (Odometer.partialProd_dvd_partialProd_mulBaseSeq_right a b k)
        (ZMod (Odometer.partialProd b k))
        ((y : ∀ j, ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) j)) k) := rfl

@[simp, grind =]
theorem coe_crtSplitEquiv_symm_apply {a b : ℕ → ℕ}
    (hcop : ∀ k, (Odometer.partialProd a k).Coprime (Odometer.partialProd b k))
    (p : InvLimOdometer a × InvLimOdometer b) (k : ℕ) :
    ((crtSplitEquiv hcop).symm p :
      ∀ j, ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) j)) k =
      ZMod.castHom (Odometer.partialProd_mulBaseSeq a b k).dvd
        (ZMod (Odometer.partialProd (Odometer.mulBaseSeq a b) k))
        ((ZMod.chineseRemainder (hcop k)).symm
          ((p.1 : ∀ j, ZMod (Odometer.partialProd a j)) k,
           (p.2 : ∀ j, ZMod (Odometer.partialProd b j)) k)) := rfl

/-- `InvLimOdometer.crtSplitEquiv` sends the canonical generator `one (mulBaseSeq a b)` to
`(one a, one b)`. -/
@[simp]
theorem crtSplitEquiv_one {a b : ℕ → ℕ}
    (hcop : ∀ k, (Odometer.partialProd a k).Coprime (Odometer.partialProd b k)) :
    crtSplitEquiv hcop (one (Odometer.mulBaseSeq a b)) = (one a, one b) := by
  apply Prod.ext <;> ext k
  · rw [coe_crtSplitEquiv_apply_fst, coe_one_apply, map_one, coe_one_apply]
  · rw [coe_crtSplitEquiv_apply_snd, coe_one_apply, map_one, coe_one_apply]

/-- `(InvLimOdometer.crtSplitEquiv hcop).toHomeomorph` is a topological conjugacy from
`addOne (mulBaseSeq a b)` to `Prod.map (addOne a) (addOne b)`. -/
theorem isTopologicalConjugacy_crtSplitEquiv {a b : ℕ → ℕ}
    (hcop : ∀ k, (Odometer.partialProd a k).Coprime (Odometer.partialProd b k)) :
    (crtSplitEquiv hcop).toHomeomorph.IsTopologicalConjugacy
      (addOne (Odometer.mulBaseSeq a b)) (Prod.map (addOne a) (addOne b)) := by
  have hconj := (crtSplitEquiv hcop).isTopologicalConjugacy_addRight (crtSplitEquiv_one hcop)
  rw [Homeomorph.isTopologicalConjugacy_iff] at hconj ⊢
  intro y
  rw [addOne_def]
  exact (hconj y).trans (Prod.ext (addOne_def a _).symm (addOne_def b _).symm)

/-- Whenever `partialProd a k` and `partialProd b k` are coprime for every `k`,
`(InvLimOdometer (mulBaseSeq a b), addOne)` is topologically conjugate to the product
`(InvLimOdometer a × InvLimOdometer b, Prod.map (addOne a) (addOne b))`. -/
theorem isTopologicallyConjugate_addOne_mulBaseSeq_of_coprime {a b : ℕ → ℕ}
    (hcop : ∀ k, (Odometer.partialProd a k).Coprime (Odometer.partialProd b k)) :
    IsTopologicallyConjugate
      (addOne (Odometer.mulBaseSeq a b)) (Prod.map (addOne a) (addOne b)) :=
  isTopologicallyConjugate_iff.mpr
    ⟨(crtSplitEquiv hcop).toHomeomorph, isTopologicalConjugacy_crtSplitEquiv hcop⟩

end InvLimOdometer

namespace Odometer

/-- Whenever `a` and `b` are odometer base sequences whose partial products are coprime at every
level `k`, `(Odometer (mulBaseSeq a b), addOne)` is topologically conjugate to
`(Odometer a × Odometer b, Prod.map (addOne a) (addOne b))`. -/
theorem isTopologicallyConjugate_addOne_mulBaseSeq_of_coprime {a b : ℕ → ℕ}
    (ha : IsBaseSeq a) (hb : IsBaseSeq b)
    (hcop : ∀ k, (partialProd a k).Coprime (partialProd b k)) :
    IsTopologicallyConjugate (addOne (mulBaseSeq a b)) (Prod.map (addOne a) (addOne b)) :=
  (isTopologicallyConjugate_addOne_invLimAddOne (ha.mul hb)).trans
    ((InvLimOdometer.isTopologicallyConjugate_addOne_mulBaseSeq_of_coprime hcop).trans
      ((isTopologicallyConjugate_addOne_invLimAddOne ha).symm.prod
        (isTopologicallyConjugate_addOne_invLimAddOne hb).symm))

/-- For coprime integers `m, n ≥ 2`, the `(m * n)`-adic odometer is topologically conjugate to the
product of the `m`-adic and `n`-adic odometers. -/
theorem isTopologicallyConjugate_addOne_constBaseSeq_mul_of_coprime {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m.Coprime n) :
    IsTopologicallyConjugate (addOne (constBaseSeq (m * n)))
      (Prod.map (addOne (constBaseSeq m)) (addOne (constBaseSeq n))) := by
  rw [← mulBaseSeq_constBaseSeq]
  refine isTopologicallyConjugate_addOne_mulBaseSeq_of_coprime
    (isBaseSeq_constBaseSeq_iff.mpr hm) (isBaseSeq_constBaseSeq_iff.mpr hn) fun k ↦ ?_
  rw [partialProd_constBaseSeq, partialProd_constBaseSeq]
  exact hmn.pow k k

/-- For `s₀, m, n ≥ 2` with `m.Coprime n` and `s₀.Coprime n`, the odometer
`(Odometer (consBaseSeq s₀ (m * n)), addOne)` is topologically conjugate to the product
`(Odometer (consBaseSeq s₀ m) × Odometer (constBaseSeq n), Prod.map addOne addOne)`. -/
theorem isTopologicallyConjugate_addOne_consBaseSeq_mul_of_coprime {s₀ m n : ℕ}
    (hs₀ : 2 ≤ s₀) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmn : m.Coprime n) (hs₀n : s₀.Coprime n) :
    IsTopologicallyConjugate (addOne (consBaseSeq s₀ (m * n)))
      (Prod.map (addOne (consBaseSeq s₀ m)) (addOne (constBaseSeq n))) := by
  have hbase_lhs : IsBaseSeq (consBaseSeq s₀ (m * n)) :=
    isBaseSeq_consBaseSeq_iff.mpr ⟨hs₀, by nlinarith⟩
  have hbase_sm : IsBaseSeq (consBaseSeq s₀ m) := isBaseSeq_consBaseSeq_iff.mpr ⟨hs₀, hm⟩
  have hbase_n : IsBaseSeq (constBaseSeq n) := isBaseSeq_constBaseSeq_iff.mpr hn
  have hcop : ∀ k, (partialProd (consBaseSeq s₀ m) k).Coprime
      (partialProd (consBaseSeq 1 n) k) := fun k ↦ by
    cases k with
    | zero => simp
    | succ k =>
      rw [partialProd_consBaseSeq_succ, partialProd_consBaseSeq_succ, one_mul]
      exact (hs₀n.pow_right k).mul_left (hmn.pow k k)
  have hsplit : IsTopologicallyConjugate (InvLimOdometer.addOne (consBaseSeq s₀ (m * n)))
      (Prod.map (InvLimOdometer.addOne (consBaseSeq s₀ m))
        (InvLimOdometer.addOne (consBaseSeq 1 n))) := by
    rw [← mulBaseSeq_consBaseSeq_consBaseSeq_one]
    exact InvLimOdometer.isTopologicallyConjugate_addOne_mulBaseSeq_of_coprime hcop
  have h1n_pos : ∀ k, 0 < consBaseSeq 1 n k := fun k ↦ by
    cases k <;> simp [Nat.pos_of_ne_zero (by omega : n ≠ 0)]
  have h1n_conj : IsTopologicallyConjugate (InvLimOdometer.addOne (consBaseSeq 1 n))
      (InvLimOdometer.addOne (constBaseSeq n)) := by
    rw [InvLimOdometer.isTopologicallyConjugate_addOne_iff_forall_dvd_partialProd h1n_pos
      hbase_n.pos]
    refine ⟨fun k ↦ ?_, fun k ↦ ⟨k + 1, ?_⟩⟩
    · cases k with
      | zero => exact ⟨0, dvd_rfl⟩
      | succ k =>
        exact ⟨k, by rw [partialProd_consBaseSeq_succ, one_mul, partialProd_constBaseSeq]⟩
    · rw [partialProd_consBaseSeq_succ, one_mul, partialProd_constBaseSeq]
  exact (isTopologicallyConjugate_addOne_invLimAddOne hbase_lhs).trans
    (hsplit.trans
      ((isTopologicallyConjugate_addOne_invLimAddOne hbase_sm).symm.prod
        (h1n_conj.trans (isTopologicallyConjugate_addOne_invLimAddOne hbase_n).symm)))

end Odometer

end CoprimeSplitting

/-! ### Section 2: Finitary Odometer Canonical Form -/

section FinitaryCanonicalForm

namespace Odometer

/-- **Canonical form for finitary odometers**: every finitary $S$-adic odometer is topologically
conjugate either to the constant base odometer `constBaseSeq n` or to `consBaseSeq m n` with
`2 ≤ m` and `m.Coprime n`, where `n = infinitePrimeDivisorsProd s` is the squarefree product of
the primes dividing infinitely many terms of `s`. -/
theorem finitary_odometer_canonical_form {s : ℕ → ℕ}
    (hs : IsBaseSeq s) (hfin : IsFinitary s) :
    IsTopologicallyConjugate (addOne s) (addOne (constBaseSeq (infinitePrimeDivisorsProd s))) ∨
      ∃ m : ℕ, 2 ≤ m ∧ m.Coprime (infinitePrimeDivisorsProd s) ∧
        IsTopologicallyConjugate (addOne s)
          (addOne (consBaseSeq m (infinitePrimeDivisorsProd s))) := by
  classical
  set n := infinitePrimeDivisorsProd s
  have hn2 : 2 ≤ n := two_le_infinitePrimeDivisorsProd hs hfin
  have hn_pos : 0 < n := pos_infinitePrimeDivisorsProd s
  have hconst : IsBaseSeq (constBaseSeq n) := isBaseSeq_constBaseSeq_iff.mpr hn2
  let F_fin : Finset ℕ :=
    (isFinitary_iff.mp hfin).toFinset.filter fun p ↦ multiplicityFn s p ≠ ⊤
  have hF_fin_mem : ∀ {p : ℕ}, p ∈ F_fin ↔
      p.Prime ∧ multiplicityFn s p ≠ 0 ∧ multiplicityFn s p ≠ ⊤ := fun {p} ↦ by
    simp only [F_fin, Finset.mem_filter, Set.Finite.mem_toFinset,
      mem_primeDivisorsOfSeq_iff_multiplicityFn_ne_zero hs.pos, and_assoc]
  have hdvd_n_iff : ∀ {p : ℕ}, p.Prime → (p ∣ n ↔ multiplicityFn s p = ⊤) := by
    intro p hp
    rw [prime_dvd_infinitePrimeDivisorsProd_iff hfin hp,
      mem_infinitePrimeDivisorsOfSeq_iff_multiplicityFn_eq_top hs.pos]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp, h⟩⟩
  by_cases hempty : F_fin = ∅
  · left
    rw [isTopologicallyConjugate_addOne_iff_multiplicityFn_eq hs hconst]
    intro p hp
    rw [multiplicityFn_constBaseSeq hn_pos hp]
    by_cases hpn : p ∣ n
    · rw [ite_eq_left hpn]; exact (hdvd_n_iff hp).mp hpn
    · rw [ite_eq_right hpn]
      have hntop : multiplicityFn s p ≠ ⊤ := fun htop ↦ hpn ((hdvd_n_iff hp).mpr htop)
      by_contra hne0
      exact Finset.notMem_empty p (hempty ▸ hF_fin_mem.mpr ⟨hp, hne0, hntop⟩)
  · right
    obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    let m : ℕ := ∏ p ∈ F_fin, p ^ (multiplicityFn s p).toNat
    have hm_pos : 0 < m := Finset.prod_pos fun p hp ↦ pow_pos (hF_fin_mem.mp hp).1.pos _
    have hm2 : 2 ≤ m := by
      rcases hF_fin_mem.mp hp₀ with ⟨hp₀_prime, hp₀_ne0, hp₀_ntop⟩
      have he_ne : (multiplicityFn s p₀).toNat ≠ 0 := fun hz ↦ by
        have hcoe := ENat.natCast_toNat hp₀_ntop
        rw [hz, Nat.cast_zero] at hcoe
        exact hp₀_ne0 hcoe.symm
      exact hp₀_prime.two_le.trans
        (Nat.le_of_dvd hm_pos ((dvd_pow_self p₀ he_ne).trans (Finset.dvd_prod_of_mem _ hp₀)))
    have hm_cop : m.Coprime n := by
      refine Finset.prod_induction (fun p ↦ p ^ (multiplicityFn s p).toNat)
        (fun x ↦ x.Coprime n) (fun _ _ ha hb ↦ ha.mul_left hb) (Nat.coprime_one_left n)
        fun p hp ↦ ?_
      rcases hF_fin_mem.mp hp with ⟨hp_prime, _, hp_ntop⟩
      exact (hp_prime.coprime_iff_not_dvd.mpr
        fun hpn ↦ hp_ntop ((hdvd_n_iff hp_prime).mp hpn)).pow_left _
    refine ⟨m, hm2, hm_cop,
      (isTopologicallyConjugate_addOne_iff_multiplicityFn_eq hs
        (isBaseSeq_consBaseSeq_iff.mpr ⟨hm2, hn2⟩)).mpr fun q hq ↦ ?_⟩
    rw [multiplicityFn_consBaseSeq hm_pos hn_pos hq]
    by_cases hqn : q ∣ n
    · rw [ite_eq_left hqn]; exact (hdvd_n_iff hq).mp hqn
    · rw [ite_eq_right hqn]
      have hq_ntop : multiplicityFn s q ≠ ⊤ := fun htop ↦ hqn ((hdvd_n_iff hq).mpr htop)
      have hfac : padicValNat q m =
          ∑ p ∈ F_fin, if q = p then (multiplicityFn s p).toNat else 0 := by
        rw [Nat.padicValNat_def, ← Nat.factorization_def m hq,
          Nat.factorization_prod (fun p hp ↦ pow_ne_zero _ (hF_fin_mem.mp hp).1.ne_zero),
          Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(hF_fin_mem.mp hp).1.factorization_pow, Finsupp.single_apply]
        by_cases hqp : p = q <;> simp [hqp, Ne.symm]
      by_cases hq_mem : q ∈ F_fin
      · rw [hfac, Finset.sum_ite_eq F_fin q, ite_eq_left hq_mem, ENat.natCast_toNat hq_ntop]
      · rw [hfac, Finset.sum_ite_eq F_fin q, ite_eq_right hq_mem, Nat.cast_zero]
        by_contra hne0
        exact hq_mem (hF_fin_mem.mpr ⟨hq, hne0, hq_ntop⟩)

end Odometer

end FinitaryCanonicalForm

/-! ### Section 3: Space-Time Column Periodicity and Conjugacy Transfer -/

section ColumnPeriodicityAndTransfer

namespace Odometer

/-- Exact formula for the `k`-th digit of the `j`-th iterate `(addOne s)^[j] z` of any element
`z : Odometer s` over an odometer base sequence `s`. -/
theorem addOne_iterate_digits {s : ℕ → ℕ} (hs : IsBaseSeq s) (z : Odometer s) (j k : ℕ) :
    ((addOne s)^[j] z).digits k =
      ((((mixedRadixNat s (k + 1) z + j) % partialProd s (k + 1)) /
        partialProd s k : ℕ) : ZMod (s k)) := by
  have : ∀ i, NeZero (s i) := hs.pi_neZero
  have hinv := congrArg (fun w : Odometer s ↦ w.digits k)
    (invLimToOdometerFun_toInvLimFun s ((addOne s)^[j] z))
  rw [invLimToOdometerFun_digits, coe_toInvLimFun_apply,
    mixedRadixEval_addOne_iterate hs j (k + 1) z, mixedRadixEval_def, ← Nat.cast_add,
    ZMod.val_natCast] at hinv
  exact hinv.symm

/-- Exact formula for the `k`-th digit of the `j`-th iterate `(addOne s)^[j] 0` starting from `0`.
-/
theorem addOne_iterate_zero_digits {s : ℕ → ℕ} (hs : IsBaseSeq s) (j k : ℕ) :
    ((addOne s)^[j] 0).digits k =
      (((j % partialProd s (k + 1)) / partialProd s k : ℕ) : ZMod (s k)) := by
  rw [addOne_iterate_digits hs 0 j k, mixedRadixNat_zero_elem, Nat.zero_add]

/-- Every digit column `j ↦ ((addOne s)^[j] z).digits k` of an odometer is periodic with period
`partialProd s (k + 1)`. -/
theorem periodic_addOne_digits {s : ℕ → ℕ} (hs : IsBaseSeq s) (z : Odometer s) (k : ℕ) :
    Function.Periodic (fun j : ℕ ↦ ((addOne s)^[j] z).digits k) (partialProd s (k + 1)) := by
  intro j
  dsimp only
  rw [addOne_iterate_digits hs z (j + partialProd s (k + 1)) k,
    addOne_iterate_digits hs z j k, ← Nat.add_assoc, Nat.add_mod_right]

/-- Every digit column `j ↦ ((addOne s)^[j] z).digits k` of an odometer has exact least positive
period `partialProd s (k + 1)`. -/
theorem hasLeastPeriod_addOne_digits {s : ℕ → ℕ} (hs : IsBaseSeq s) (z : Odometer s)
    (k : ℕ) :
    HasLeastPeriod (fun j : ℕ ↦ ((addOne s)^[j] z).digits k) (partialProd s (k + 1)) := by
  refine hasLeastPeriod_iff.mpr
    ⟨partialProd_pos hs.pos (k + 1), periodic_addOne_digits hs z k, fun L hL hper ↦ ?_⟩
  by_contra! hlt
  set P := partialProd s k
  set Q := partialProd s (k + 1)
  set r := mixedRadixNat s (k + 1) z
  have hP_pos : 0 < P := partialProd_pos hs.pos k
  have hQ_eq : Q = P * s k := partialProd_succ s k
  have hr_lt : r < Q := mixedRadixNat_lt_partialProd hs.pos (k + 1) z
  have hsk : 2 ≤ s k := hs k
  have : NeZero (s k) := hs.neZero k
  let c : ℕ := Q - r
  let g : ℕ → ZMod (s k) := fun t ↦ (((t % Q) / P : ℕ) : ZMod (s k))
  have hshift : ∀ t : ℕ, ((addOne s)^[c + t] z).digits k = g t := fun t ↦ by
    rw [addOne_iterate_digits hs z (c + t) k, show r + (c + t) = Q + t by omega, Nat.add_mod_left]
  have hg_per : Function.Periodic g L := fun t ↦ by
    rw [← hshift (t + L), ← hshift t, ← Nat.add_assoc]; exact hper (c + t)
  by_cases hLP : L < P
  · have h0 := hg_per (P - L)
    have hP_lt_Q : P < Q := by rw [hQ_eq]; nlinarith
    have hLHS : g (P - L + L) = (1 : ZMod (s k)) := by
      simp only [g, Nat.sub_add_cancel hLP.le, Nat.mod_eq_of_lt hP_lt_Q, Nat.div_self hP_pos,
        Nat.cast_one]
    have hRHS : g (P - L) = (0 : ZMod (s k)) := by
      have hltP : P - L < P := by omega
      simp only [g, Nat.mod_eq_of_lt (hltP.trans hP_lt_Q), Nat.div_eq_of_lt hltP, Nat.cast_zero]
    rw [hLHS, hRHS, ZMod.one_eq_zero_iff] at h0
    omega
  · push Not at hLP
    have h0 := hg_per 0
    have hLHS : g (0 + L) = ((L / P : ℕ) : ZMod (s k)) := by
      simp only [g, Nat.zero_add, Nat.mod_eq_of_lt hlt]
    have hRHS : g 0 = (0 : ZMod (s k)) := by simp [g]
    rw [hLHS, hRHS] at h0
    have hq_pos : 0 < L / P := Nat.div_pos hLP hP_pos
    have hq_lt : L / P < s k := by
      rw [Nat.div_lt_iff_lt_mul hP_pos, Nat.mul_comm]; exact hQ_eq ▸ hlt
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hq_lt, ZMod.val_zero] at hval
    omega

/-- The minimal shift period of the `k`-th digit column `j ↦ ((addOne s)^[j] z).digits k` equals
`partialProd s (k + 1)`. -/
theorem seqMinimalPeriod_addOne_digits {s : ℕ → ℕ} (hs : IsBaseSeq s) (z : Odometer s)
    (k : ℕ) :
    seqMinimalPeriod (fun j : ℕ ↦ ((addOne s)^[j] z).digits k) = partialProd s (k + 1) :=
  (hasLeastPeriod_iff_minimalPeriod_eq (partialProd_pos hs.pos (k + 1))).mp
    (hasLeastPeriod_addOne_digits hs z k)

/-- A natural number `p` belongs to `primeDivisorsOfSeq s` if and only if `p` is prime and divides
the minimal period of some digit column `j ↦ ((addOne s)^[j] z).digits k`. -/
theorem mem_primeDivisorsOfSeq_iff_dvd_seqMinimalPeriod_digits {s : ℕ → ℕ} (hs : IsBaseSeq s)
    (z : Odometer s) {p : ℕ} :
    p ∈ primeDivisorsOfSeq s ↔
      p.Prime ∧
        ∃ k : ℕ, p ∣ seqMinimalPeriod (fun j : ℕ ↦ ((addOne s)^[j] z).digits k) := by
  rw [mem_primeDivisorsOfSeq_iff_dvd_partialProd]
  refine and_congr_right fun hp ↦ ?_
  simp only [seqMinimalPeriod_addOne_digits hs z]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k + 1, hk⟩⟩
  cases k with
  | zero => rw [partialProd_zero] at hk; exact absurd hk hp.not_dvd_one
  | succ k => exact ⟨k, hk⟩

section ObservableTransfer

variable {s : ℕ → ℕ} {X D : Type*} [TopologicalSpace X] [TopologicalSpace D]
  [DiscreteTopology D] {f : X → X} {e : Odometer s ≃ₜ X} {obs : X → D}

/-- Under any topological conjugacy `e : Odometer s ≃ₜ X` from `(Odometer s, addOne s)` to
`(X, f)`, every continuous discrete-valued observable `obs : X → D` has a uniform period
`partialProd s M` along every forward `f`-orbit `j ↦ obs (f^[j] x)`. -/
theorem exists_periodic_partialProd_of_isTopologicalConjugacy (hs : IsBaseSeq s)
    (he : e.IsTopologicalConjugacy (addOne s) f) (hobs : Continuous obs) :
    ∃ M : ℕ,
      ∀ x : X, Function.Periodic (fun j : ℕ ↦ obs (f^[j] x)) (partialProd s M) := by
  have : ∀ k, NeZero (s k) := hs.pi_neZero
  let h : InvLimOdometer s ≃ₜ X := (toInvLim s).toHomeomorph.symm.trans e
  have hh : h.IsTopologicalConjugacy (InvLimOdometer.addOne s) f :=
    (isTopologicalConjugacy_toInvLim hs).symm.trans he
  obtain ⟨M, hM⟩ := InvLimOdometer.exists_coord_zero_imp_eq_of_continuous_discrete hs.pos
    (hobs.comp h.continuous)
  refine ⟨M, fun x j ↦ ?_⟩
  let u : InvLimOdometer s := h.symm x
  have hiter : ∀ n : ℕ, f^[n] x = h ((InvLimOdometer.addOne s)^[n] u) := fun n ↦ by
    have heq := (hh.iterate n).eq u
    simp only [u, Homeomorph.apply_symm_apply] at heq
    exact heq.symm
  dsimp only
  rw [hiter (j + partialProd s M), hiter j]
  refine hM _ _ ?_
  rw [InvLimOdometer.coe_iterate_apply, InvLimOdometer.coe_iterate_apply, Nat.cast_add,
    ZMod.natCast_self, _root_.add_zero]

/-- Under any topological conjugacy `e : Odometer s ≃ₜ X` from `(Odometer s, addOne s)` to
`(X, f)`, for every continuous discrete-valued observable `obs : X → D`, there exists a uniform
level `M` such that `seqMinimalPeriod (fun j ↦ obs (f^[j] x)) ∣ partialProd s M` for all
`x : X`. -/
theorem exists_seqMinimalPeriod_dvd_partialProd_of_isTopologicalConjugacy (hs : IsBaseSeq s)
    (he : e.IsTopologicalConjugacy (addOne s) f) (hobs : Continuous obs) :
    ∃ M : ℕ,
      ∀ x : X, seqMinimalPeriod (fun j : ℕ ↦ obs (f^[j] x)) ∣ partialProd s M := by
  obtain ⟨M, hM⟩ := exists_periodic_partialProd_of_isTopologicalConjugacy hs he hobs
  exact ⟨M, fun x ↦ periodic_iff_seqMinimalPeriod_dvd.mp (hM x)⟩

/-- Under any topological conjugacy `e : Odometer s ≃ₜ X` from `(Odometer s, addOne s)` to
`(X, f)`, every continuous discrete-valued observable `obs : X → D` produces a genuinely periodic
sequence (`0 < seqMinimalPeriod`) along every forward orbit. -/
theorem seqMinimalPeriod_pos_of_isTopologicalConjugacy (hs : IsBaseSeq s)
    (he : e.IsTopologicalConjugacy (addOne s) f) (hobs : Continuous obs) (x : X) :
    0 < seqMinimalPeriod (fun j : ℕ ↦ obs (f^[j] x)) := by
  obtain ⟨M, hM⟩ := exists_periodic_partialProd_of_isTopologicalConjugacy hs he hobs
  exact seqMinimalPeriod_pos_of_periodic (partialProd_pos hs.pos M) (hM x)

end ObservableTransfer

private lemma exists_finset_eq_imp_eq_of_compact_pi_discrete
    {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]
    {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    {X : Set (∀ i, A i)} [CompactSpace X] {g : X → D} (hg : Continuous g) :
    ∃ I : Finset ι,
      ∀ y₁ y₂ : X, (∀ i ∈ I, y₁.1 i = y₂.1 i) → g y₁ = g y₂ := by
  have hloc : ∀ y : X,
      ∃ I : Finset ι, ∀ w : X, (∀ i ∈ I, w.1 i = y.1 i) → g w = g y := fun y ↦ by
    have hopen : IsOpen (g ⁻¹' {g y}) := (isOpen_discrete {g y}).preimage hg
    rw [isOpen_induced_iff] at hopen
    obtain ⟨V, hV, hVeq⟩ := hopen
    have hyV : y.1 ∈ V := by have : y ∈ g ⁻¹' {g y} := rfl; rwa [← hVeq] at this
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hV y.1 hyV
    refine ⟨I, fun w hw ↦ ?_⟩
    have hwV : w.1 ∈ V := hIu fun i hi ↦ by rw [hw i hi]; exact (hu i hi).2
    have hwmem : w ∈ g ⁻¹' {g y} := by rwa [← hVeq]
    exact hwmem
  classical
  choose I_fn hI_fn using hloc
  let U : X → Set X := fun y ↦ {w : X | ∀ i ∈ I_fn y, w.1 i = y.1 i}
  have hUopen : ∀ y : X, IsOpen (U y) := fun y ↦ by
    have hset : U y = ⋂ i ∈ I_fn y, (fun w : X ↦ w.1 i) ⁻¹' {y.1 i} := by ext w; simp [U]
    rw [hset]
    exact isOpen_biInter_finset fun i _ ↦
      (isOpen_discrete _).preimage ((continuous_apply i).comp continuous_subtype_val)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hUopen
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, fun _ _ ↦ rfl⟩)
  refine ⟨F.biUnion I_fn, fun y₁ y₂ hy₁₂ ↦ ?_⟩
  obtain ⟨y, hyF, hy₁⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ y₁))
  have hy₂ : ∀ i ∈ I_fn y, y₂.1 i = y.1 i := fun i hi ↦
    (hy₁₂ i (Finset.mem_biUnion.mpr ⟨y, hyF, hi⟩)).symm.trans (hy₁ i hi)
  exact (hI_fn y y₁ hy₁).trans (hI_fn y y₂ hy₂).symm

section ProductColumnTransfer

variable {s : ℕ → ℕ} {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
  {X : Set (∀ i, A i)} {T : (∀ i, A i) → (∀ i, A i)}

private lemma spaceTimeColumn_eq_restrict (hX : IsClosedInvariant T X) (x : X) (i : ι) :
    spaceTimeColumn T x.1 i = fun j : ℕ ↦ ((hX.restrict)^[j] x).1 i := by
  ext j
  rw [spaceTimeColumn_apply, ← hX.coe_restrict_iterate_apply j x]

variable [∀ i, DiscreteTopology (A i)]

/-- For any closed invariant subset `X` of a discrete product space `∀ i, A i` whose restriction
`hX.restrict` is topologically conjugate to `(Odometer s, addOne s)`, every space-time column
of every point `x : X` has strictly positive minimal period. -/
theorem columnMinimalPeriod_pos_of_isTopologicalConjugacy (hs : IsBaseSeq s)
    (hX : IsClosedInvariant T X) {e : Odometer s ≃ₜ X}
    (he : e.IsTopologicalConjugacy (addOne s) hX.restrict) (x : X) (i : ι) :
    0 < columnMinimalPeriod T x.1 i := by
  rw [columnMinimalPeriod_def, spaceTimeColumn_eq_restrict hX x i]
  exact seqMinimalPeriod_pos_of_isTopologicalConjugacy hs he
    ((continuous_apply i).comp continuous_subtype_val) x

/-- For any closed invariant subset `X` of a discrete product space `∀ i, A i` whose restriction
`hX.restrict` is topologically conjugate to `(Odometer s, addOne s)`, every column minimal period
divides some partial product `partialProd s m`. -/
theorem exists_columnMinimalPeriod_dvd_partialProd_of_isTopologicalConjugacy (hs : IsBaseSeq s)
    (hX : IsClosedInvariant T X) {e : Odometer s ≃ₜ X}
    (he : e.IsTopologicalConjugacy (addOne s) hX.restrict) (x : X) (i : ι) :
    ∃ m : ℕ, columnMinimalPeriod T x.1 i ∣ partialProd s m := by
  obtain ⟨m, hm⟩ := exists_seqMinimalPeriod_dvd_partialProd_of_isTopologicalConjugacy hs he
    ((continuous_apply i).comp continuous_subtype_val)
  refine ⟨m, ?_⟩
  rw [columnMinimalPeriod_def, spaceTimeColumn_eq_restrict hX x i]
  exact hm x

/-- **Product-space column prime-divisor characterization**: if `(Odometer s, addOne s)` is
topologically conjugate to the restriction of `T` on a closed invariant subset `X` of a discrete
product space `∀ i, A i`, then for every seed `x : X` and every prime `p`, `p` divides some base
`s k` if and only if `p` divides the minimal period of some column in the space-time diagram of
`(T, x.1)`. -/
theorem mem_primeDivisorsOfSeq_iff_dvd_columnMinimalPeriod_of_isTopologicalConjugacy
    (hs : IsBaseSeq s) (hX : IsClosedInvariant T X) {e : Odometer s ≃ₜ X}
    (he : e.IsTopologicalConjugacy (addOne s) hX.restrict) (x : X) {p : ℕ} (hp : p.Prime) :
    p ∈ primeDivisorsOfSeq s ↔ ∃ i : ι, p ∣ columnMinimalPeriod T x.1 i := by
  constructor
  · intro hp_mem
    have : ∀ j, NeZero (s j) := hs.pi_neZero
    have : CompactSpace X := e.compactSpace
    obtain ⟨_, k, hpsk⟩ := mem_primeDivisorsOfSeq_iff.mp hp_mem
    have hpk : p ∣ partialProd s (k + 1) :=
      hpsk.trans (dvd_partialProd_of_lt s (Nat.lt_succ_self k))
    let g : X → ZMod (s k) := fun y ↦ (e.symm y).digits k
    have hg : Continuous g := (continuous_digit s k).comp e.symm.continuous
    obtain ⟨I, hI⟩ := exists_finset_eq_imp_eq_of_compact_pi_discrete hg
    let L : ℕ := I.lcm fun i ↦ columnMinimalPeriod T x.1 i
    have hper_g : Function.Periodic (fun j : ℕ ↦ ((addOne s)^[j] (e.symm x)).digits k) L := by
      intro j
      have hagree : ∀ i ∈ I,
          (((hX.restrict)^[j + L] x : X) : ∀ i, A i) i =
            (((hX.restrict)^[j] x : X) : ∀ i, A i) i := fun i hi ↦ by
        rw [hX.coe_restrict_iterate_apply, hX.coe_restrict_iterate_apply]
        exact (periodic_spaceTimeColumn_iff_columnMinimalPeriod_dvd.mpr (Finset.dvd_lcm hi)) j
      have hg_eq := hI ((hX.restrict)^[j + L] x) ((hX.restrict)^[j] x) hagree
      have hsymm_iter : ∀ n : ℕ, e.symm ((hX.restrict)^[n] x) = (addOne s)^[n] (e.symm x) :=
        fun n ↦ (he.symm.iterate n).eq x
      simpa only [g, hsymm_iter] using hg_eq
    have hdvd_L : partialProd s (k + 1) ∣ L := by
      rw [← seqMinimalPeriod_addOne_digits hs (e.symm x) k]
      exact periodic_iff_seqMinimalPeriod_dvd.mp hper_g
    have hL_dvd_prod : L ∣ ∏ i ∈ I, columnMinimalPeriod T x.1 i :=
      Finset.lcm_dvd fun i hi ↦ Finset.dvd_prod_of_mem _ hi
    obtain ⟨i, _, hi⟩ := hp.prime.exists_mem_finset_dvd ((hpk.trans hdvd_L).trans hL_dvd_prod)
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    obtain ⟨m, hm⟩ :=
      exists_columnMinimalPeriod_dvd_partialProd_of_isTopologicalConjugacy hs hX he x i
    exact mem_primeDivisorsOfSeq_iff_dvd_partialProd.mpr ⟨hp, m, hi.trans hm⟩

end ProductColumnTransfer

end Odometer

end ColumnPeriodicityAndTransfer

/-! ### Section 4: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private theorem exists_coprime_splitting_witnesses :
    let s6 := Odometer.constBaseSeq 6
    let s2 := Odometer.constBaseSeq 2
    let s3 := Odometer.constBaseSeq 3
    let s56 := Odometer.consBaseSeq 5 6
    let s52 := Odometer.consBaseSeq 5 2
    Nontrivial (Odometer s6) ∧ Nontrivial (Odometer s56) ∧
      Nonempty (InvLimOdometer s6 ≃ₜ+ InvLimOdometer s2 × InvLimOdometer s3) ∧
      IsTopologicallyConjugate (Odometer.addOne s6)
        (Prod.map (Odometer.addOne s2) (Odometer.addOne s3)) ∧
      IsTopologicallyConjugate (Odometer.addOne s56)
        (Prod.map (Odometer.addOne s52) (Odometer.addOne s3)) := by
  dsimp only
  have hs6 : Odometer.IsBaseSeq (Odometer.constBaseSeq 6) :=
    Odometer.isBaseSeq_constBaseSeq_iff.mpr (by decide)
  have hs56 : Odometer.IsBaseSeq (Odometer.consBaseSeq 5 6) :=
    Odometer.isBaseSeq_consBaseSeq_iff.mpr ⟨by decide, by decide⟩
  have hcop23 : Nat.Coprime 2 3 := by decide
  have hcop53 : Nat.Coprime 5 3 := by decide
  have hcop_prod : ∀ k, (Odometer.partialProd (Odometer.constBaseSeq 2) k).Coprime
      (Odometer.partialProd (Odometer.constBaseSeq 3) k) := fun k ↦ by
    rw [Odometer.partialProd_constBaseSeq, Odometer.partialProd_constBaseSeq]
    exact hcop23.pow k k
  have hmul : Odometer.mulBaseSeq (Odometer.constBaseSeq 2) (Odometer.constBaseSeq 3) =
      Odometer.constBaseSeq 6 := Odometer.mulBaseSeq_constBaseSeq 2 3
  refine ⟨⟨0, Odometer.one _, (Odometer.one_ne_zero hs6).symm⟩,
    ⟨0, Odometer.one _, (Odometer.one_ne_zero hs56).symm⟩,
    ⟨hmul ▸ InvLimOdometer.crtSplitEquiv hcop_prod⟩,
    Odometer.isTopologicallyConjugate_addOne_constBaseSeq_mul_of_coprime
      (by decide : 2 ≤ 2) (by decide : 2 ≤ 3) hcop23,
    Odometer.isTopologicallyConjugate_addOne_consBaseSeq_mul_of_coprime
      (by decide : 2 ≤ 5) (by decide : 2 ≤ 2) (by decide : 2 ≤ 3) hcop23 hcop53⟩

private theorem exists_column_periodicity_witness :
    let s := Odometer.consBaseSeq 2 3
    let T : (∀ k : ℕ, ZMod (s k)) → (∀ k : ℕ, ZMod (s k)) :=
      fun x ↦ (Odometer.homeomorphPi s) (Odometer.addOne s ((Odometer.homeomorphPi s).symm x))
    let x₀ : ∀ k : ℕ, ZMod (s k) := Odometer.homeomorphPi s 0
    Nontrivial (Odometer s) ∧
      seqMinimalPeriod (fun j : ℕ ↦ ((Odometer.addOne s)^[j] 0).digits 0) = 2 ∧
      seqMinimalPeriod (fun j : ℕ ↦ ((Odometer.addOne s)^[j] 0).digits 1) = 6 ∧
      (∀ i : ℕ, 0 < columnMinimalPeriod T x₀ i) ∧
      (∃ i : ℕ, 2 ∣ columnMinimalPeriod T x₀ i) ∧
      (∃ i : ℕ, 3 ∣ columnMinimalPeriod T x₀ i) ∧
      (∀ i : ℕ, ¬ 5 ∣ columnMinimalPeriod T x₀ i) := by
  dsimp only
  set s := Odometer.consBaseSeq 2 3
  set T : (∀ k : ℕ, ZMod (s k)) → (∀ k : ℕ, ZMod (s k)) :=
    fun x ↦ (Odometer.homeomorphPi s) (Odometer.addOne s ((Odometer.homeomorphPi s).symm x))
  set x₀ : ∀ k : ℕ, ZMod (s k) := Odometer.homeomorphPi s 0
  have hs : Odometer.IsBaseSeq s :=
    Odometer.isBaseSeq_consBaseSeq_iff.mpr ⟨by decide, by decide⟩
  have hX : IsClosedInvariant T Set.univ := isClosedInvariant_univ T
  let e : Odometer s ≃ₜ (Set.univ : Set (∀ k : ℕ, ZMod (s k))) :=
    (Odometer.homeomorphPi s).trans (Homeomorph.Set.univ _).symm
  have he : e.IsTopologicalConjugacy (Odometer.addOne s) hX.restrict := by
    rw [Homeomorph.isTopologicalConjugacy_iff]
    intro z
    apply Subtype.ext
    simp [e, T]
  let x : (Set.univ : Set (∀ k : ℕ, ZMod (s k))) := ⟨x₀, Set.mem_univ _⟩
  have h2 : 2 ∈ Odometer.primeDivisorsOfSeq s :=
    Odometer.mem_primeDivisorsOfSeq_iff.mpr ⟨Nat.prime_two, 0, by simp [s]⟩
  have h3 : 3 ∈ Odometer.primeDivisorsOfSeq s :=
    Odometer.mem_primeDivisorsOfSeq_iff.mpr ⟨Nat.prime_three, 1, by simp [s]⟩
  have h5 : 5 ∉ Odometer.primeDivisorsOfSeq s := fun hmem ↦ by
    obtain ⟨_, i, hi⟩ := Odometer.mem_primeDivisorsOfSeq_iff.mp hmem
    cases i with
    | zero =>
      rw [show s 0 = 2 from Odometer.consBaseSeq_zero 2 3] at hi
      exact absurd hi (by decide)
    | succ k =>
      rw [show s (k + 1) = 3 from Odometer.consBaseSeq_succ 2 3 k] at hi
      exact absurd hi (by decide)
  refine ⟨⟨0, Odometer.one _, (Odometer.one_ne_zero hs).symm⟩, ?_, ?_,
    fun i ↦ Odometer.columnMinimalPeriod_pos_of_isTopologicalConjugacy hs hX he x i,
    (Odometer.mem_primeDivisorsOfSeq_iff_dvd_columnMinimalPeriod_of_isTopologicalConjugacy
      hs hX he x Nat.prime_two).mp h2,
    (Odometer.mem_primeDivisorsOfSeq_iff_dvd_columnMinimalPeriod_of_isTopologicalConjugacy
      hs hX he x Nat.prime_three).mp h3, ?_⟩
  · rw [Odometer.seqMinimalPeriod_addOne_digits hs 0 0, Odometer.partialProd_one]
    exact Odometer.consBaseSeq_zero 2 3
  · rw [Odometer.seqMinimalPeriod_addOne_digits hs 0 1, Odometer.partialProd_consBaseSeq_succ]
    decide
  · intro i hi
    exact h5
      ((Odometer.mem_primeDivisorsOfSeq_iff_dvd_columnMinimalPeriod_of_isTopologicalConjugacy
        hs hX he x (by decide : Nat.Prime 5)).mpr ⟨i, hi⟩)

end Witnesses

end PaperLib.Dynamics
