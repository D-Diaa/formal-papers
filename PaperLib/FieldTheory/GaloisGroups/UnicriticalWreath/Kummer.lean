module

public import PaperLib.FieldTheory.GaloisGroups.UnicriticalWreath.Basic

import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries

/-!
# Cyclotomic Invariance and $s$-Adic Kummer Independence for Unicritical Polynomials

Let $K$ be a field, $d \ge 1$ with $(d : K) \ne 0$, and $c \in K$, and consider the unicritical
polynomial $f(X) = X^d + c \in K[X]$ over $\mathrm{RatFunc}\,K$. This module establishes the
cyclotomic and $s$-adic Kummer independence pillars:

1. **Cyclotomic Galois invariance and irreducibility over $(\mathrm{RatFunc}\,K)(\xi)$**:
   `Polynomial.cyclotomicGalImage_ratFunc_eq` shows that adjoining a primitive $d$-th root of unity
   $\xi$ to `RatFunc K` produces the same cyclotomic Galois image in
   $(\mathbb{Z}/d\mathbb{Z})^\times$ as adjoining $\xi$ to $K$,
   `Polynomial.finrank_adjoin_isPrimitiveRoot_eq_card_cyclotomicGalImage` computes
   $[L(\xi) : L] = |I_L(\xi)|$, and
   `Polynomial.irreducible_iteratedPreimagePoly_over_adjoin_isPrimitiveRoot` proves that
   $f^{[n]}(X) - t$ remains irreducible over $(\mathrm{RatFunc}\,K)(\xi)$.
2. **$s$-adic Hensel lifting and Kummer independence
   (`Polynomial.unicritical_kummer_independence`)**:
   Assuming $0$ is wandering under $x \mapsto x^d + c$, $f^{[n]}(X) - f^{[n+1]}(0)$ is separable
   with simple root $c$ over $\overline{K}$. Lifting its $d^n$ roots via Hensel's lemma to
   `PowerSeries (AlgebraicClosure K)` and embedding into `LaurentSeries (AlgebraicClosure K)` via
   $t \mapsto f^{[n+1]}(0) + s$ produces a valuation sending exactly one factor $w - c$ to
   $\exp(-1)$ and all others to $1$, forcing $d \mid e(w)$ whenever
   $\prod_{w \in f^{-n}(t)} (w - c)^{e(w)} \in E_n^{\times d}$.

## Main declarations

* `Polynomial.cyclotomicGalImage_ratFunc_eq`
* `Polynomial.finrank_adjoin_isPrimitiveRoot_eq_card_cyclotomicGalImage`
* `Polynomial.irreducible_iteratedPreimagePoly_over_adjoin_isPrimitiveRoot`
* `Polynomial.unicritical_kummer_independence`
-/

@[expose] public section

open Polynomial IntermediateField Module

namespace Polynomial

/-! ### 1. Cyclotomic Galois Invariance and Irreducibility over `(RatFunc K)⟮ξ⟯` -/

section CyclotomicRatFunc

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
  [IsScalarTower K (RatFunc K) E]

private lemma algebraMap_ratFunc_mem_adjoin {K' : IntermediateField K E} (r : RatFunc K) :
    algebraMap (RatFunc K) E r ∈
      IntermediateField.adjoin K'
        ({algebraMap (RatFunc K) E (RatFunc.X : RatFunc K)} : Set E) := by
  set tE : E := algebraMap (RatFunc K) E (RatFunc.X : RatFunc K)
  have hpoly : ∀ p : K[X], algebraMap (RatFunc K) E (algebraMap K[X] (RatFunc K) p) ∈
      IntermediateField.adjoin K' ({tE} : Set E) := fun p ↦ by
    have heq : algebraMap (RatFunc K) E (algebraMap K[X] (RatFunc K) p) = aeval tE p := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial k a =>
        rw [← C_mul_X_pow_eq_monomial]
        simp only [map_mul, map_pow, aeval_C, aeval_X]
        rw [RatFunc.algebraMap_C,
          show RatFunc.C a = algebraMap K (RatFunc K) a from rfl,
          ← IsScalarTower.algebraMap_apply K (RatFunc K) E, RatFunc.algebraMap_X]
    rw [heq, aeval_def, Polynomial.eval₂_eq_sum]
    refine sum_mem fun k _ ↦ mul_mem ?_ (pow_mem (IntermediateField.subset_adjoin K' _ rfl) k)
    exact (IntermediateField.adjoin K' ({tE} : Set E)).algebraMap_mem
      ⟨algebraMap K E (p.coeff k), K'.algebraMap_mem (p.coeff k)⟩
  refine RatFunc.induction_on' r fun p q _ ↦ ?_
  rw [RatFunc.mk_eq_div, map_div₀]
  exact div_mem (hpoly p) (hpoly q)

private lemma carrier_adjoin_ratFunc_eq_adjoin_tE {ξ : E} :
    (((RatFunc K)⟮ξ⟯ : IntermediateField (RatFunc K) E) : Set E) =
      (IntermediateField.adjoin K⟮ξ⟯
        ({algebraMap (RatFunc K) E (RatFunc.X : RatFunc K)} : Set E) : Set E) := by
  set tE : E := algebraMap (RatFunc K) E (RatFunc.X : RatFunc K)
  set F := (RatFunc K)⟮ξ⟯
  set M := IntermediateField.adjoin K⟮ξ⟯ ({tE} : Set E)
  ext x
  constructor
  · intro hx
    let M' : IntermediateField (RatFunc K) E :=
      { carrier := (M : Set E)
        add_mem' := M.add_mem'
        zero_mem' := M.zero_mem'
        mul_mem' := M.mul_mem'
        one_mem' := M.one_mem'
        inv_mem' := M.inv_mem'
        algebraMap_mem' := fun r ↦ algebraMap_ratFunc_mem_adjoin (K' := K⟮ξ⟯) r }
    have hξM : ξ ∈ M' := M.algebraMap_mem ⟨ξ, mem_adjoin_simple_self K ξ⟩
    exact (IntermediateField.adjoin_simple_le_iff.mpr hξM : F ≤ M') hx
  · intro hx
    have hKξ_le : (K⟮ξ⟯ : Set E) ⊆ (F : Set E) := fun y hy ↦ by
      let F_K : IntermediateField K E := F.restrictScalars K
      exact (IntermediateField.adjoin_simple_le_iff.mpr
        (mem_adjoin_simple_self (RatFunc K) ξ) : K⟮ξ⟯ ≤ F_K) hy
    let F_Kξ : IntermediateField K⟮ξ⟯ E :=
      { carrier := (F : Set E)
        add_mem' := F.add_mem'
        zero_mem' := F.zero_mem'
        mul_mem' := F.mul_mem'
        one_mem' := F.one_mem'
        inv_mem' := F.inv_mem'
        algebraMap_mem' := fun y ↦ hKξ_le y.2 }
    have htF : tE ∈ F_Kξ := F.algebraMap_mem (RatFunc.X : RatFunc K)
    exact (IntermediateField.adjoin_simple_le_iff.mpr htF : M ≤ F_Kξ) hx

private lemma transcendental_tE_over_adjoin_isPrimitiveRoot {d : ℕ} [NeZero d] {ξ : E}
    (hξ : IsPrimitiveRoot ξ d) :
    Transcendental K⟮ξ⟯ (algebraMap (RatFunc K) E (RatFunc.X : RatFunc K)) := by
  have hξ_int : IsIntegral K ξ :=
    ⟨X ^ d - 1, monic_X_pow_sub_C 1 (NeZero.ne d), by simp [hξ.pow_eq_one]⟩
  have _ : Algebra.IsAlgebraic K K⟮ξ⟯ := IntermediateField.isAlgebraic_adjoin_simple hξ_int
  intro halg
  have htK : IsAlgebraic K (algebraMap (RatFunc K) E (RatFunc.X : RatFunc K)) :=
    halg.restrictScalars K
  exact (RatFunc.transcendental_X (K := K))
    ((isAlgebraic_algebraMap_iff (algebraMap (RatFunc K) E).injective).mp htK)

/-- **Cyclotomic Galois invariance over `RatFunc K`**: adjoining a primitive $d$-th root of unity
$\xi$ to `RatFunc K` has the same cyclotomic Galois image in $(\mathbb{Z}/d\mathbb{Z})^\times$ as
adjoining $\xi$ to $K$. -/
theorem cyclotomicGalImage_ratFunc_eq {d : ℕ} [NeZero d] {ξ : E} (hξ : IsPrimitiveRoot ξ d) :
    cyclotomicGalImage (RatFunc K) hξ = cyclotomicGalImage K hξ := by
  set tE : E := algebraMap (RatFunc K) E (RatFunc.X : RatFunc K)
  set F := (RatFunc K)⟮ξ⟯
  set M := IntermediateField.adjoin K⟮ξ⟯ ({tE} : Set E)
  have hcar : (F : Set E) = (M : Set E) := carrier_adjoin_ratFunc_eq_adjoin_tE (K := K) (ξ := ξ)
  refine le_antisymm ?_ ?_
  · rintro a ⟨τ, rfl⟩
    let KξF : IntermediateField K F :=
      IntermediateField.adjoin K
        ({(⟨ξ, mem_adjoin_simple_self (RatFunc K) ξ⟩ : F)} : Set F)
    have hξF : IsPrimitiveRoot (⟨ξ, mem_adjoin_simple_self (RatFunc K) ξ⟩ : F) d :=
      isPrimitiveRoot_adjoinSimple (L := RatFunc K) hξ
    have _ : Normal K KξF := normal_adjoin_isPrimitiveRoot (L := K) hξF
    let τ_sub : KξF ≃ₐ[K] KξF := (τ.restrictScalars K).restrictNormal KξF
    let eKξ : KξF ≃ₐ[K] K⟮ξ⟯ :=
      { toFun := fun y ↦ ⟨y.1.1, by
          have hy : (y.1 : E) ∈ KξF.map (F.val.restrictScalars K) := ⟨y.1, y.2, rfl⟩
          simpa [KξF, IntermediateField.adjoin_map] using hy⟩
        invFun := fun y ↦ ⟨⟨y.1, by
          have hle : K⟮ξ⟯ ≤ F.restrictScalars K :=
            IntermediateField.adjoin_simple_le_iff.mpr (mem_adjoin_simple_self (RatFunc K) ξ)
          exact hle y.2⟩, by
          have hy : (y : E) ∈ KξF.map (F.val.restrictScalars K) := by
            rw [IntermediateField.adjoin_map]
            simp
          obtain ⟨z, hz, hzy⟩ := hy
          exact (Subtype.ext hzy : z = ⟨y.1, _⟩) ▸ hz⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    let φ : K⟮ξ⟯ ≃ₐ[K] K⟮ξ⟯ := eKξ.symm.trans (τ_sub.trans eKξ)
    refine ⟨φ, Units.ext (ZMod.val_injective d ?_)⟩
    have h1 : (φ ⟨ξ, mem_adjoin_simple_self K ξ⟩ : E) =
        (τ ⟨ξ, mem_adjoin_simple_self (RatFunc K) ξ⟩ : E) := by
      change ((τ_sub ⟨⟨ξ, _⟩, mem_adjoin_simple_self K _⟩ : KξF).1 : E) = _
      exact congrArg Subtype.val (AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) KξF
        ⟨⟨ξ, mem_adjoin_simple_self (RatFunc K) ξ⟩, mem_adjoin_simple_self K _⟩)
    have h2 : ξ ^ ((isPrimitiveRoot_adjoinSimple (L := K) hξ).autToPow K φ : ZMod d).val =
        (φ ⟨ξ, mem_adjoin_simple_self K ξ⟩ : E) :=
      (SubmonoidClass.coe_pow (⟨ξ, mem_adjoin_simple_self K ξ⟩ : K⟮ξ⟯) _).symm.trans
        (congrArg Subtype.val ((isPrimitiveRoot_adjoinSimple (L := K) hξ).autToPow_spec K φ))
    have h3 : ξ ^ (hξF.autToPow (RatFunc K) τ : ZMod d).val =
        (τ ⟨ξ, mem_adjoin_simple_self (RatFunc K) ξ⟩ : E) :=
      (SubmonoidClass.coe_pow (⟨ξ, mem_adjoin_simple_self (RatFunc K) ξ⟩ : F) _).symm.trans
        (congrArg Subtype.val (hξF.autToPow_spec (RatFunc K) τ))
    exact hξ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (h2.trans (h1.trans h3.symm))
  · rintro a ⟨φ, rfl⟩
    have ht_tr := transcendental_tE_over_adjoin_isPrimitiveRoot (K := K) hξ
    let eRat : RatFunc K⟮ξ⟯ ≃ₐ[K⟮ξ⟯] M := RatFunc.algEquivOfTranscendental tE ht_tr
    let Φpoly : K⟮ξ⟯[X] ≃+* K⟮ξ⟯[X] := Polynomial.mapEquiv φ.toRingEquiv
    let Φ : RatFunc K⟮ξ⟯ ≃+* RatFunc K⟮ξ⟯ := IsFractionRing.ringEquivOfRingEquiv Φpoly
    let eFM : F ≃+* M :=
      { toFun := fun y ↦ ⟨y.1, by change (y : E) ∈ (M : Set E); rw [← hcar]; exact y.2⟩
        invFun := fun y ↦ ⟨y.1, by change (y : E) ∈ (F : Set E); rw [hcar]; exact y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    let τRing : F ≃+* F :=
      eFM.trans (eRat.toRingEquiv.symm.trans (Φ.trans (eRat.toRingEquiv.trans eFM.symm)))
    have hΦ_alg : ∀ p : K⟮ξ⟯[X], Φ (algebraMap K⟮ξ⟯[X] (RatFunc K⟮ξ⟯) p) =
        algebraMap K⟮ξ⟯[X] (RatFunc K⟮ξ⟯) (Φpoly p) := fun p ↦
      IsFractionRing.ringEquivOfRingEquiv_algebraMap Φpoly p
    have hτ_Kξ : ∀ y : K⟮ξ⟯,
        (τRing ⟨y.1, by change (y : E) ∈ (F : Set E); rw [hcar]; exact M.algebraMap_mem y⟩ : E) =
          (φ y : E) := by
      intro y
      have h1 : eRat.symm ⟨y.1, M.algebraMap_mem y⟩ = RatFunc.C y := by
        apply eRat.injective; rw [eRat.apply_symm_apply]
        exact Subtype.ext (by
          change (y : E) = (eRat (algebraMap K⟮ξ⟯ (RatFunc K⟮ξ⟯) y) : E)
          rw [eRat.commutes]; rfl)
      have h2 : Φ (RatFunc.C y) = RatFunc.C (φ y) := by
        rw [← RatFunc.algebraMap_C, hΦ_alg]
        simp [Φpoly, RatFunc.algebraMap_C]
      change (eRat (Φ (eRat.symm ⟨y.1, M.algebraMap_mem y⟩)) : E) = (φ y : E)
      rw [h1, h2]
      simpa using congrArg Subtype.val (eRat.commutes (φ y))
    have hτ_tE : (τRing ⟨tE, F.algebraMap_mem (RatFunc.X : RatFunc K)⟩ : E) = tE := by
      have h1 : eRat.symm ⟨tE, IntermediateField.subset_adjoin K⟮ξ⟯ _ rfl⟩ = RatFunc.X := by
        apply eRat.injective; rw [eRat.apply_symm_apply]
        exact Subtype.ext (RatFunc.algEquivOfTranscendental_X tE ht_tr).symm
      have h2 : Φ RatFunc.X = RatFunc.X := by
        rw [← RatFunc.algebraMap_X, hΦ_alg]; simp [Φpoly, RatFunc.algebraMap_X]
      change (eRat (Φ (eRat.symm ⟨tE, IntermediateField.subset_adjoin K⟮ξ⟯ _ rfl⟩)) : E) = tE
      rw [h1, h2]
      exact RatFunc.algEquivOfTranscendental_X tE ht_tr
    have hτ_comm :
        ∀ r : RatFunc K, τRing (algebraMap (RatFunc K) F r) = algebraMap (RatFunc K) F r := by
      intro r
      have hpoly : ∀ p : K[X], τRing (algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) p)) =
          algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) p) := fun p ↦ by
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial k a =>
          rw [← C_mul_X_pow_eq_monomial]
          simp only [map_mul, map_pow]
          congr 1
          · apply Subtype.ext
            have hC : (algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) (C a)) : E) =
                algebraMap K E a := by
              rw [RatFunc.algebraMap_C]
              exact (IsScalarTower.algebraMap_apply K (RatFunc K) E a).symm
            have haKξ : algebraMap K E a = (algebraMap K K⟮ξ⟯ a : E) := rfl
            have harg : algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) (C a)) =
                ⟨(algebraMap K K⟮ξ⟯ a : E),
                  by change (algebraMap K E a) ∈ (F : Set E)
                     rw [hcar]; exact M.algebraMap_mem (algebraMap K K⟮ξ⟯ a)⟩ :=
              Subtype.ext hC
            rw [harg, hτ_Kξ (algebraMap K K⟮ξ⟯ a), φ.commutes a]
          · congr 1
            apply Subtype.ext
            have hX : algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) X) =
                ⟨tE, F.algebraMap_mem (RatFunc.X : RatFunc K)⟩ := Subtype.ext (by
              simp [tE, RatFunc.algebraMap_X])
            rw [hX, hτ_tE]
      refine RatFunc.induction_on' r fun p q _ ↦ ?_
      rw [RatFunc.mk_eq_div, map_div₀, map_div₀, hpoly p, hpoly q]
    let τ : F ≃ₐ[RatFunc K] F := { τRing with commutes' := hτ_comm }
    refine ⟨τ, Units.ext (ZMod.val_injective d ?_)⟩
    have h1 : (τ ⟨ξ, mem_adjoin_simple_self (RatFunc K) ξ⟩ : E) =
        (φ ⟨ξ, mem_adjoin_simple_self K ξ⟩ : E) :=
      hτ_Kξ ⟨ξ, mem_adjoin_simple_self K ξ⟩
    have h2 : ξ ^ ((isPrimitiveRoot_adjoinSimple (L := RatFunc K) hξ).autToPow
        (RatFunc K) τ : ZMod d).val =
        (τ ⟨ξ, mem_adjoin_simple_self (RatFunc K) ξ⟩ : E) :=
      (SubmonoidClass.coe_pow (⟨ξ, mem_adjoin_simple_self (RatFunc K) ξ⟩ : F) _).symm.trans
        (congrArg Subtype.val
          ((isPrimitiveRoot_adjoinSimple (L := RatFunc K) hξ).autToPow_spec (RatFunc K) τ))
    have h3 : ξ ^ ((isPrimitiveRoot_adjoinSimple (L := K) hξ).autToPow K φ : ZMod d).val =
        (φ ⟨ξ, mem_adjoin_simple_self K ξ⟩ : E) :=
      (SubmonoidClass.coe_pow (⟨ξ, mem_adjoin_simple_self K ξ⟩ : K⟮ξ⟯) _).symm.trans
        (congrArg Subtype.val ((isPrimitiveRoot_adjoinSimple (L := K) hξ).autToPow_spec K φ))
    exact hξ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (h2.trans (h1.trans h3.symm))

/-- Over any field $L$ with $(d : L) \ne 0$, $[L(\xi) : L] = |I_L(\xi)|$. -/
theorem finrank_adjoin_isPrimitiveRoot_eq_card_cyclotomicGalImage {L : Type*} [Field L]
    [Algebra L E] {d : ℕ} [NeZero d] (hdL : (d : L) ≠ 0) {ξ : E} (hξ : IsPrimitiveRoot ξ d) :
    finrank L L⟮ξ⟯ = Nat.card (cyclotomicGalImage L hξ) := by
  have hξ_int : IsIntegral L ξ :=
    ⟨X ^ d - 1, monic_X_pow_sub_C 1 (NeZero.ne d), by simp [hξ.pow_eq_one]⟩
  have _ : FiniteDimensional L L⟮ξ⟯ := IntermediateField.adjoin.finiteDimensional hξ_int
  have _ : Normal L L⟮ξ⟯ := normal_adjoin_isPrimitiveRoot hξ
  have hsep_ξ : IsSeparable L ξ := by
    have hdvd : minpoly L ξ ∣ X ^ d - C (1 : L) :=
      minpoly.dvd L ξ (by simp [hξ.pow_eq_one])
    exact (separable_X_pow_sub_C (1 : L) hdL one_ne_zero).of_dvd hdvd
  have _ : Algebra.IsSeparable L L⟮ξ⟯ :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable L E).mpr (by simpa using hsep_ξ)
  have _ : IsGalois L L⟮ξ⟯ := ⟨⟩
  have hinj : Function.Injective ((isPrimitiveRoot_adjoinSimple (L := L) hξ).autToPow L) := by
    intro σ τ hστ
    have hξ_eq : σ ⟨ξ, mem_adjoin_simple_self L ξ⟩ = τ ⟨ξ, mem_adjoin_simple_self L ξ⟩ := by
      rw [← (isPrimitiveRoot_adjoinSimple (L := L) hξ).autToPow_spec L σ,
        ← (isPrimitiveRoot_adjoinSimple (L := L) hξ).autToPow_spec L τ, hστ]
    exact AlgEquiv.coe_toAlgHom_injective <| IntermediateField.algHom_ext_of_eq_adjoin L rfl
      fun y hy ↦ by
        obtain rfl : y = ξ := Set.mem_singleton_iff.mp hy
        exact hξ_eq
  rw [← IsGalois.card_aut_eq_finrank L L⟮ξ⟯, cyclotomicGalImage_def]
  exact Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv

/-- **Irreducibility over the cyclotomic rational function field**: for $d > 0$ and any $c \in K$,
`iteratedPreimagePoly d (X ^ d + C c) 1 n RatFunc.X` remains irreducible after base change to
`(RatFunc K)⟮ξ⟯`. -/
theorem irreducible_iteratedPreimagePoly_over_adjoin_isPrimitiveRoot {d : ℕ} [NeZero d] (c : K)
    {ξ : E} (hξ : IsPrimitiveRoot ξ d) (n : ℕ) :
    Irreducible ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) (RatFunc K)⟮ξ⟯)) := by
  set tE : E := algebraMap (RatFunc K) E (RatFunc.X : RatFunc K)
  set F := (RatFunc K)⟮ξ⟯
  set M := IntermediateField.adjoin K⟮ξ⟯ ({tE} : Set E)
  have hcar : (F : Set E) = (M : Set E) := carrier_adjoin_ratFunc_eq_adjoin_tE (K := K) (ξ := ξ)
  have ht_tr := transcendental_tE_over_adjoin_isPrimitiveRoot (K := K) hξ
  have hirr_M : Irreducible (iteratedPreimagePoly d (X ^ d + C (algebraMap K K⟮ξ⟯ c)) 1 n
      (AdjoinSimple.gen K⟮ξ⟯ tE)) :=
    irreducible_iteratedPreimagePoly_adjoin
      (isRationalMapPair_X_pow_add_C_one (NeZero.pos d) (algebraMap K K⟮ξ⟯ c))
      (one_le_pow₀ (NeZero.pos d)) ht_tr
  let eMF : M ≃+* F :=
    { toFun := fun y ↦ ⟨y.1, by change (y : E) ∈ (F : Set E); rw [hcar]; exact y.2⟩
      invFun := fun y ↦ ⟨y.1, by change (y : E) ∈ (M : Set E); rw [← hcar]; exact y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hmap_eq : (iteratedPreimagePoly d (X ^ d + C (algebraMap K K⟮ξ⟯ c)) 1 n
      (AdjoinSimple.gen K⟮ξ⟯ tE)).mapEquiv eMF =
      (iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map
        (algebraMap (RatFunc K) F) := by
    have hdeg_K := (isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c).natDegree_left_le
    have hdeg_Kξ := (isRationalMapPair_X_pow_add_C_one (NeZero.pos d)
      (algebraMap K K⟮ξ⟯ c)).natDegree_left_le
    rw [iteratedPreimagePoly_one_right hdeg_Kξ, iteratedPreimagePoly_one_right hdeg_K,
      Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map, mapEquiv_apply,
      Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map]
    have hgen : (eMF : M →+* F) (AdjoinSimple.gen K⟮ξ⟯ tE) =
        algebraMap (RatFunc K) F (RatFunc.X : RatFunc K) := Subtype.ext rfl
    have hpoly : ∀ m : ℕ, ((X ^ d + C (algebraMap K K⟮ξ⟯ c) : K⟮ξ⟯[X]).polyIterate m) =
        ((X ^ d + C c : K[X]).polyIterate m).map (algebraMap K K⟮ξ⟯) := fun m ↦ by
      induction m with
      | zero => simp [polyIterate_zero]
      | succ m ih =>
        rw [polyIterate_succ, polyIterate_succ, ih, Polynomial.map_comp]
        simp [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [hgen, hpoly n, Polynomial.map_map]
    congr 1; congr 1
    refine RingHom.ext fun a ↦ Subtype.ext ?_
    change algebraMap K E a = algebraMap (RatFunc K) E (algebraMap K (RatFunc K) a)
    exact IsScalarTower.algebraMap_apply K (RatFunc K) E a
  rw [← hmap_eq, MulEquiv.irreducible_iff]
  exact hirr_M

end CyclotomicRatFunc

/-! ### 2. $s$-Adic Hensel Lifting and Exact Kummer Independence -/

section SAdicHenselAndKummer

private lemma powerSeries_coeff_one_pow {Ω : Type*} [CommRing Ω] (u : PowerSeries Ω) (k : ℕ) :
    PowerSeries.coeff 1 (u ^ k) =
      (k : Ω) * (PowerSeries.constantCoeff u) ^ (k - 1) * PowerSeries.coeff 1 u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hanti : (Finset.HasAntidiagonal.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} := by
      decide
    rw [pow_succ, PowerSeries.coeff_mul, hanti, Finset.sum_pair (by decide)]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]
      ring

private lemma powerSeries_coeff_one_eval₂ {Ω : Type*} [CommRing Ω] (p : Ω[X])
    (u : PowerSeries Ω) :
    PowerSeries.coeff 1 (p.eval₂ PowerSeries.C u) =
      p.derivative.eval (PowerSeries.constantCoeff u) * PowerSeries.coeff 1 u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add, map_add, eval_add, hp, hq, add_mul]
  | monomial k a =>
    simp only [eval₂_monomial, PowerSeries.coeff_C_mul, powerSeries_coeff_one_pow,
      derivative_monomial, eval_monomial]
    ring

private lemma val_ofPowerSeries_eq_one {Ω : Type*} [Field Ω] {g : PowerSeries Ω}
    (h0 : PowerSeries.constantCoeff g ≠ 0) :
    Valued.v (HahnSeries.ofPowerSeries ℤ Ω g : LaurentSeries Ω) = 1 := by
  have hg_ne : (HahnSeries.ofPowerSeries ℤ Ω g : LaurentSeries Ω) ≠ 0 := fun h ↦ by
    have hg0 : g = 0 := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := Ω) (by simpa using h)
    exact h0 (by rw [hg0, map_zero])
  have hle :
      Valued.v (HahnSeries.ofPowerSeries ℤ Ω g : LaurentSeries Ω) ≤ WithZero.exp (0 : ℤ) := by
    simpa using (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero Ω g (d := 0)).mpr
      (fun _ hn ↦ absurd hn (Nat.not_lt_zero _))
  have hnotle : ¬ Valued.v (HahnSeries.ofPowerSeries ℤ Ω g : LaurentSeries Ω) ≤
      WithZero.exp (-1 : ℤ) := by
    intro h
    have hc0 := (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero Ω g (d := 1)).mp
      (by simpa using h) 0 Nat.zero_lt_one
    exact h0 (by simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc0)
  have hne0 : Valued.v (HahnSeries.ofPowerSeries ℤ Ω g : LaurentSeries Ω) ≠ 0 := by
    simp [hg_ne]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v (HahnSeries.ofPowerSeries ℤ Ω g : LaurentSeries Ω) =
      WithZero.exp m := ⟨WithZero.log _, (WithZero.exp_log hne0).symm⟩
  rw [hm] at hle hnotle ⊢
  have hm0 : m ≤ 0 := WithZero.exp_le_exp.mp hle
  have hm1 : ¬ m ≤ -1 := fun h ↦ hnotle (WithZero.exp_le_exp.mpr h)
  have : m = 0 := by omega
  rw [this]; exact WithZero.exp_zero

private lemma val_ofPowerSeries_eq_exp_neg_one {Ω : Type*} [Field Ω] {g : PowerSeries Ω}
    (h0 : PowerSeries.constantCoeff g = 0) (h1 : PowerSeries.coeff 1 g ≠ 0) :
    Valued.v (HahnSeries.ofPowerSeries ℤ Ω g : LaurentSeries Ω) = WithZero.exp (-1 : ℤ) := by
  have hg_ne : (HahnSeries.ofPowerSeries ℤ Ω g : LaurentSeries Ω) ≠ 0 := fun h ↦ by
    have hg0 : g = 0 := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := Ω) (by simpa using h)
    exact h1 (by rw [hg0, map_zero])
  have hle :
      Valued.v (HahnSeries.ofPowerSeries ℤ Ω g : LaurentSeries Ω) ≤ WithZero.exp (-1 : ℤ) :=
    (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero Ω g (d := 1)).mpr fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hnotle : ¬ Valued.v (HahnSeries.ofPowerSeries ℤ Ω g : LaurentSeries Ω) ≤
      WithZero.exp (-2 : ℤ) := by
    intro h
    exact h1 ((LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero Ω g (d := 2)).mp
      (by simpa using h) 1 (by omega))
  have hne0 : Valued.v (HahnSeries.ofPowerSeries ℤ Ω g : LaurentSeries Ω) ≠ 0 := by
    simp [hg_ne]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v (HahnSeries.ofPowerSeries ℤ Ω g : LaurentSeries Ω) =
      WithZero.exp m := ⟨WithZero.log _, (WithZero.exp_log hne0).symm⟩
  rw [hm] at hle hnotle ⊢
  have hm1 : m ≤ -1 := WithZero.exp_le_exp.mp hle
  have hm2 : ¬ m ≤ -2 := fun h ↦ hnotle (WithZero.exp_le_exp.mpr h)
  have : m = -1 := by omega
  rw [this]

private lemma polyIterate_X_pow_add_C_monic {K : Type*} [CommRing K] [IsDomain K] {d : ℕ}
    (hd : 0 < d) (c : K) (n : ℕ) : ((X ^ d + C c : K[X]).polyIterate n).Monic := by
  have hf_monic : (X ^ d + C c : K[X]).Monic :=
    Monic.add_of_left (monic_X_pow d)
      (degree_C_le.trans_lt (by rw [degree_X_pow]; exact_mod_cast hd))
  have hf_deg : (X ^ d + C c : K[X]).natDegree = d := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using hd),
      natDegree_X_pow]
  induction n with
  | zero => simp [polyIterate_zero, monic_X]
  | succ m ih =>
    rw [polyIterate_succ]
    exact hf_monic.comp ih (by rw [natDegree_polyIterate, hf_deg]; exact pow_ne_zero m hd.ne')

private lemma aeval_polyIterate_X_pow_add_C {K Ω : Type*} [CommRing K] [CommRing Ω]
    [Algebra K Ω] (d : ℕ) (c : K) (n : ℕ) (x : Ω) :
    aeval x ((X ^ d + C c : K[X]).polyIterate n) =
      (fun y : Ω ↦ y ^ d + algebraMap K Ω c)^[n] x := by
  induction n with
  | zero => simp [polyIterate_zero]
  | succ m ih =>
    rw [polyIterate_succ, aeval_comp, ih, Function.iterate_succ_apply']
    simp

private lemma derivative_polyIterate_X_pow_add_C_ne_zero {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] {d : ℕ} (hd : 0 < d) (hdK : (d : K) ≠ 0) (c : K)
    (hwand : Function.Injective (fun m : ℕ ↦ (fun x : K ↦ x ^ d + c)^[m] 0))
    (n : ℕ) {r : Ω}
    (hr : aeval r ((X ^ d + C c : K[X]).polyIterate n) =
      algebraMap K Ω ((fun x : K ↦ x ^ d + c)^[n + 1] 0)) :
    aeval r (((X ^ d + C c : K[X]).polyIterate n).derivative) ≠ 0 := by
  have hdΩ : (d : Ω) ≠ 0 := by
    rw [show (d : Ω) = algebraMap K Ω (d : K) by simp]
    exact (map_ne_zero_iff _ (algebraMap K Ω).injective).mpr hdK
  have hderiv : ∀ m : ℕ,
      aeval r (((X ^ d + C c : K[X]).polyIterate m).derivative) =
        (d : Ω) ^ m * ∏ j ∈ Finset.range m,
          ((fun y : Ω ↦ y ^ d + algebraMap K Ω c)^[j] r) ^ (d - 1) := fun m ↦ by
    induction m with
    | zero => simp [polyIterate_zero]
    | succ k ih =>
      rw [polyIterate_succ, derivative_comp, map_mul, aeval_comp, ih, Finset.prod_range_succ,
        aeval_polyIterate_X_pow_add_C, derivative_add, derivative_X_pow, derivative_C, add_zero,
        aeval_mul, aeval_C, aeval_X_pow, map_natCast, pow_succ]
      ring
  rw [hderiv n]
  intro h0
  rcases mul_eq_zero.mp h0 with hd0 | hprod0
  · exact pow_ne_zero n hdΩ hd0
  · rw [Finset.prod_eq_zero_iff] at hprod0
    obtain ⟨k, hk_mem, hk0⟩ := hprod0
    have hk_lt : k < n := Finset.mem_range.mp hk_mem
    rcases eq_or_ne d 1 with rfl | hd1
    · simp at hk0
    · have hfk0 : (fun y : Ω ↦ y ^ d + algebraMap K Ω c)^[k] r = 0 :=
        pow_eq_zero_iff (by omega : d - 1 ≠ 0) |>.mp hk0
      have hcomm : ∀ m : ℕ, (fun y : Ω ↦ y ^ d + algebraMap K Ω c)^[m] 0 =
          algebraMap K Ω ((fun x : K ↦ x ^ d + c)^[m] 0) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm => simp [Function.iterate_succ_apply', ihm]
      have hsplit_n : (fun y : Ω ↦ y ^ d + algebraMap K Ω c)^[n] r =
          (fun y : Ω ↦ y ^ d + algebraMap K Ω c)^[n - k]
            ((fun y : Ω ↦ y ^ d + algebraMap K Ω c)^[k] r) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk_lt.le]
      rw [aeval_polyIterate_X_pow_add_C, hsplit_n, hfk0, hcomm (n - k)] at hr
      have heq := hwand ((algebraMap K Ω).injective hr)
      omega

private lemma transcendental_C_add_X_laurentSeries {Ω : Type*} [Field Ω] (a : Ω) :
    Transcendental Ω (HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.C a + PowerSeries.X) :
      LaurentSeries Ω) := by
  have heval_eq : ∀ q : Ω[X],
      aeval (HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.C a + PowerSeries.X) :
        LaurentSeries Ω) q =
        HahnSeries.ofPowerSeries ℤ Ω ((q.comp (X + C a) : Ω[X]) : PowerSeries Ω) := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [map_add, add_comp, h₁, h₂, Polynomial.coe_add, map_add]
    | monomial k b =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, aeval_C, aeval_X,
        mul_comp, C_comp, pow_comp, X_comp, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X]
      rw [add_comm PowerSeries.X (PowerSeries.C a)]
      rfl
  intro ⟨p, hp0, hpeval⟩
  have hcomp_ne : p.comp (X + C a) ≠ 0 := fun h0 ↦ hp0 <| by
    have h1 := congrArg (fun q : Ω[X] ↦ q.comp (X - C a)) h0
    simp only [Polynomial.zero_comp, Polynomial.comp_assoc, add_comp, X_comp, C_comp,
      sub_add_cancel, comp_X] at h1
    exact h1
  rw [heval_eq p] at hpeval
  have hps0 : ((p.comp (X + C a) : Ω[X]) : PowerSeries Ω) = 0 :=
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := Ω) (by simpa using hpeval)
  exact hcomp_ne (Polynomial.coe_eq_zero_iff.mp hps0)

/-- **Exact Kummer independence for unicritical polynomials with wandering critical point $0$**:
let $K$ be a field, $d > 0$ with $(d : K) \ne 0$, $c \in K$ such that $0$ is wandering under
$x \mapsto x^d + c$, and $E / \mathrm{RatFunc}\,K$ a splitting extension of level $n$ containing a
primitive $d$-th root of unity $\xi$. Inside $E_n = (\mathrm{RatFunc}\,K)(\xi)(f^{-n}(t))$, if a
product $\prod_{w \in f^{-n}(t)} (w - c)^{e(w)}$ is a $d$-th power in $E_n^\times$, then
$d \mid e(w)$ for every $w \in f^{-n}(t)$. -/
theorem unicritical_kummer_independence {K E : Type*} [Field K] [Field E] [Algebra K E]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    {d : ℕ} [NeZero d] (hdK : (d : K) ≠ 0) (c : K)
    (hwand : Function.Injective (fun m : ℕ ↦ (fun x : K ↦ x ^ d + c)^[m] 0))
    {ξ : E} (hξ : IsPrimitiveRoot ξ d) (n : ℕ)
    (hsplit : ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits)
    (e : (iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E → ℤ)
    (hpow : ∃ u : (IntermediateField.adjoin (RatFunc K)⟮ξ⟯
        ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E))ˣ,
      (∏ w : (iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E,
        ((w : E) - algebraMap K E c) ^ (e w)) = ((u : _) : E) ^ d) :
    ∀ w, (d : ℤ) ∣ e w := by
  classical
  rcases eq_or_ne d 1 with rfl | hd1
  · intro _; simp
  let f : K[X] := X ^ d + C c
  let h := isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c
  let ht := RatFunc.transcendental_X (K := K)
  let F : IntermediateField (RatFunc K) E := (RatFunc K)⟮ξ⟯
  let Fn := iteratedPreimagePoly d f 1 n (RatFunc.X : RatFunc K)
  let Rn := Fn.rootSet E
  let En : IntermediateField F E := IntermediateField.adjoin F Rn
  set Ω := AlgebraicClosure K
  set t₀ : K := (fun x : K ↦ x ^ d + c)^[n + 1] 0
  have ht₀_eq : (fun x : K ↦ x ^ d + c)^[n] c = t₀ := by
    simp [t₀, Function.iterate_succ_apply, zero_pow (NeZero.ne d)]
  let Pn : K[X] := f.polyIterate n - C t₀
  have hfn_monic : (f.polyIterate n).Monic := polyIterate_X_pow_add_C_monic (NeZero.pos d) c n
  have hPn_monic : Pn.Monic := by
    refine hfn_monic.sub_of_left ?_
    have hdeg_pos : 0 < (f.polyIterate n).natDegree := by
      rw [natDegree_polyIterate, (show f.natDegree = d by
        rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using NeZero.pos d),
          natDegree_X_pow])]
      exact Nat.pos_of_ne_zero (pow_ne_zero n (NeZero.ne d))
    exact degree_C_le.trans_lt (by
      rw [degree_eq_natDegree hfn_monic.ne_zero]; exact_mod_cast hdeg_pos)
  have hPn_deg : Pn.natDegree = d ^ n := by
    rw [show Pn.natDegree = (f.polyIterate n).natDegree from natDegree_sub_C]
    rw [natDegree_polyIterate, show f.natDegree = d by
      rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using NeZero.pos d),
        natDegree_X_pow]]
  have hPn_simple : ∀ r ∈ Pn.rootSet Ω, aeval r Pn.derivative ≠ 0 := fun r hr ↦ by
    have hr0 := aeval_eq_zero_of_mem_rootSet hr
    rw [map_sub, aeval_C, sub_eq_zero] at hr0
    simpa [Pn, derivative_sub, derivative_C] using
      derivative_polyIterate_X_pow_add_C_ne_zero (NeZero.pos d) hdK c hwand n hr0
  have hPn_sep : (Pn.map (algebraMap K Ω)).Separable := by
    rw [separable_def]
    refine EuclideanDomain.isCoprime_of_dvd (mt And.left (hPn_monic.map _).ne_zero) ?_
    intro g hg_nonunit _ hg1 hg2
    have hg_deg : g.degree ≠ 0 := fun hd0 ↦
      hg_nonunit (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g hg_deg
    have hr1 : aeval r Pn = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact eval_eq_zero_of_dvd_of_eval_eq_zero hg1 hr
    have hr_mem : r ∈ Pn.rootSet Ω := (mem_rootSet_of_ne hPn_monic.ne_zero).mpr hr1
    have hr2 : aeval r Pn.derivative = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, ← derivative_map]
      exact eval_eq_zero_of_dvd_of_eval_eq_zero hg2 hr
    exact hPn_simple r hr_mem hr2
  have hcard_Pn : Nat.card (Pn.rootSet Ω) = d ^ n := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree
      ((separable_map (algebraMap K Ω)).mp hPn_sep) (IsAlgClosed.splits _), hPn_deg]
  -- Hensel lift every root of `Pn` to a root of `f^{[n]}(X) - (t₀ + s)` in `PowerSeries Ω`.
  let ιPS : K →+* PowerSeries Ω := PowerSeries.C.comp (algebraMap K Ω)
  let s_ps : PowerSeries Ω := PowerSeries.C (algebraMap K Ω t₀) + PowerSeries.X
  let Qn : (PowerSeries Ω)[X] := (f.polyIterate n).map ιPS - C s_ps
  have hQn_monic : Qn.Monic := by
    have hm : ((f.polyIterate n).map ιPS).Monic := hfn_monic.map ιPS
    refine hm.sub_of_left ?_
    have hdeg_pos : 0 < ((f.polyIterate n).map ιPS).natDegree := by
      rw [hfn_monic.natDegree_map ιPS, natDegree_polyIterate, show f.natDegree = d by
        rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using NeZero.pos d),
          natDegree_X_pow]]
      exact Nat.pos_of_ne_zero (pow_ne_zero n (NeZero.ne d))
    exact degree_C_le.trans_lt (by rw [degree_eq_natDegree hm.ne_zero]; exact_mod_cast hdeg_pos)
  have hlift : ∀ r : Pn.rootSet Ω, ∃ r' : PowerSeries Ω,
      Qn.IsRoot r' ∧ PowerSeries.constantCoeff r' = r.1 := fun r ↦ by
    have hconst_eval : PowerSeries.constantCoeff (Qn.eval (PowerSeries.C r.1)) = 0 := by
      have h1 := Polynomial.hom_eval₂ Qn (RingHom.id _) PowerSeries.constantCoeff
        (PowerSeries.C r.1)
      have hmap : Qn.map PowerSeries.constantCoeff = Pn.map (algebraMap K Ω) := by
        simp only [Qn, Pn, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map, s_ps, map_add]
        congr 1; ext a; simp
      have h0 : aeval r.1 Pn = 0 := aeval_eq_zero_of_mem_rootSet r.2
      simp only [RingHom.comp_id, eval₂_id, PowerSeries.constantCoeff_C] at h1
      change PowerSeries.constantCoeff (Qn.eval (PowerSeries.C r.1)) = 0
      rw [h1, ← eval_map, hmap, eval_map, ← aeval_def, h0]
    have hmemI :
        Qn.eval (PowerSeries.C r.1) ∈ (Ideal.span {PowerSeries.X} : Ideal (PowerSeries Ω)) := by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]; exact hconst_eval
    have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {PowerSeries.X} : Ideal (PowerSeries Ω))
        (Qn.derivative.eval (PowerSeries.C r.1))) := by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      have hmap :
          Qn.derivative.map PowerSeries.constantCoeff = Pn.derivative.map (algebraMap K Ω) := by
        have hι : PowerSeries.constantCoeff.comp ιPS = algebraMap K Ω :=
          RingHom.ext fun _ ↦ by simp [ιPS]
        simp only [Qn, Pn, derivative_sub, derivative_C, sub_zero, derivative_map,
          Polynomial.map_map, hι]
      have h1 := Polynomial.hom_eval₂ Qn.derivative (RingHom.id _) PowerSeries.constantCoeff
        (PowerSeries.C r.1)
      simp only [RingHom.comp_id, eval₂_id, PowerSeries.constantCoeff_C] at h1
      change PowerSeries.constantCoeff (Qn.derivative.eval (PowerSeries.C r.1)) ≠ 0
      rw [h1, ← eval_map, hmap, eval_map, ← aeval_def]
      exact hPn_simple r.1 r.2
    obtain ⟨r', hr'root, hr'diff⟩ :=
      HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) Qn hQn_monic (PowerSeries.C r.1)
        hmemI hunit
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
      sub_eq_zero] at hr'diff
    exact ⟨r', hr'root, hr'diff⟩
  choose liftRoot hlift_root hlift_const using hlift
  have hc_mem_Pn : algebraMap K Ω c ∈ Pn.rootSet Ω := by
    rw [mem_rootSet_of_ne hPn_monic.ne_zero, map_sub, aeval_polyIterate_X_pow_add_C, aeval_C]
    have hcomm : ∀ m : ℕ, (fun y : Ω ↦ y ^ d + algebraMap K Ω c)^[m] (algebraMap K Ω c) =
        algebraMap K Ω ((fun x : K ↦ x ^ d + c)^[m] c) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm => simp [Function.iterate_succ_apply', ihm]
    rw [hcomm n, ht₀_eq, sub_self]
  let rc : Pn.rootSet Ω := ⟨algebraMap K Ω c, hc_mem_Pn⟩
  have hlift_c_coeff1 :
      PowerSeries.coeff 1 (liftRoot rc - PowerSeries.C (algebraMap K Ω c)) ≠ 0 := by
    have hroot := hlift_root rc
    rw [IsRoot.def, eval_sub, eval_C, sub_eq_zero] at hroot
    have hmap_eval : ((f.polyIterate n).map ιPS).eval (liftRoot rc) =
        ((f.polyIterate n).map (algebraMap K Ω)).eval₂ PowerSeries.C (liftRoot rc) := by
      rw [eval_map, eval₂_map]
    rw [hmap_eval] at hroot
    have hc1 := congrArg (PowerSeries.coeff 1) hroot
    rw [powerSeries_coeff_one_eval₂, hlift_const rc] at hc1
    have hs1 : PowerSeries.coeff 1 s_ps = 1 := by simp [s_ps]
    rw [hs1] at hc1
    intro h0
    have h0' : PowerSeries.coeff 1 (liftRoot rc) = 0 := by
      simpa [map_sub, PowerSeries.coeff_C] using h0
    rw [h0', mul_zero] at hc1
    exact zero_ne_one hc1
  -- Embed `RatFunc K` -> `F` -> `En` into `LaurentSeries Ω` sending `t ↦ t₀ + s`.
  let S := LaurentSeries Ω
  let s_laur : S := HahnSeries.ofPowerSeries ℤ Ω s_ps
  let ιS : K →+* S := (HahnSeries.ofPowerSeries ℤ Ω).comp ιPS
  let φ_poly : K[X] →+* S := Polynomial.eval₂RingHom ιS s_laur
  have hφ_poly_inj : Function.Injective φ_poly := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have htr := transcendental_C_add_X_laurentSeries (algebraMap K Ω t₀)
    refine htr ⟨p.map (algebraMap K Ω), Polynomial.map_ne_zero hp0, ?_⟩
    have hring : (algebraMap Ω S).comp (algebraMap K Ω) = ιS :=
      RingHom.ext fun a ↦ by
        rw [RingHom.comp_apply, LaurentSeries.algebraMap_apply, ← HahnSeries.ofPowerSeries_C]
        rfl
    rw [aeval_def, eval₂_map, hring]
    exact hp
  let φ_L : RatFunc K →+* S := IsFractionRing.lift hφ_poly_inj
  have hφ_L_C : ∀ a : K, φ_L (algebraMap K (RatFunc K) a) = ιS a := fun a ↦ by
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, IsFractionRing.lift_algebraMap]
    simp [φ_poly]
  have hφ_L_X : φ_L (RatFunc.X : RatFunc K) = s_laur := by
    rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap]
    simp [φ_poly]
  -- Extend `φ_L` to `F = (RatFunc K)⟮ξ⟯` via a root of `minpoly (RatFunc K) ξ` in `Ω ⊂ S`.
  let _ : Algebra (RatFunc K) S := φ_L.toAlgebra
  have hξ_int : IsIntegral (RatFunc K) ξ :=
    ⟨X ^ d - 1, monic_X_pow_sub_C 1 (NeZero.ne d), by simp [hξ.pow_eq_one]⟩
  have hmin_dvd : (minpoly (RatFunc K) ξ).map φ_L ∣ (X ^ d - C (1 : S)) := by
    have hdvd : minpoly (RatFunc K) ξ ∣ X ^ d - C (1 : RatFunc K) :=
      minpoly.dvd (RatFunc K) ξ (by simp [hξ.pow_eq_one])
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using
      Polynomial.map_dvd φ_L hdvd
  have hmin_splits : ((minpoly (RatFunc K) ξ).map (algebraMap (RatFunc K) S)).Splits := by
    have hΩ_splits : ((X ^ d - C (1 : Ω) : Ω[X]).map (HahnSeries.C : Ω →+* S)).Splits :=
      (IsAlgClosed.splits (X ^ d - C (1 : Ω) : Ω[X])).map (HahnSeries.C : Ω →+* S)
    have hS_splits : (X ^ d - C (1 : S) : S[X]).Splits := by
      simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using
        hΩ_splits
    exact hS_splits.of_dvd (X_pow_sub_C_ne_zero (NeZero.pos d) (1 : S)) hmin_dvd
  have hmin_deg : ((minpoly (RatFunc K) ξ).map (algebraMap (RatFunc K) S)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (algebraMap (RatFunc K) S).injective]
    exact ne_of_gt (minpoly.degree_pos hξ_int)
  obtain ⟨ξ_S, hξ_S⟩ := hmin_splits.exists_eval_eq_zero hmin_deg
  let pb := IntermediateField.adjoin.powerBasis hξ_int
  let φ_F : F →ₐ[RatFunc K] S := pb.lift ξ_S (by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, aeval_def,
      eval₂_eq_eval_map]
    exact hξ_S)
  -- Extend `φ_F` to `En` via `IsSplittingField.lift` because `Fn` splits in `S` via `{liftRoot r}`.
  let _ : Algebra F S := φ_F.toRingHom.toAlgebra
  have _ : IsScalarTower (RatFunc K) F S := IsScalarTower.of_algebraMap_eq fun r ↦
    (φ_F.commutes r).symm
  have hFn_map_S : (Fn.map (algebraMap (RatFunc K) F)).map (algebraMap F S) =
      Qn.map (HahnSeries.ofPowerSeries ℤ Ω) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq (RatFunc K) F S]
    have hdeg_f := h.natDegree_left_le
    rw [show Fn = (f.polyIterate n).map (algebraMap K (RatFunc K)) - C (RatFunc.X : RatFunc K) from
      iteratedPreimagePoly_one_right hdeg_f n (RatFunc.X : RatFunc K)]
    simp only [Qn, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map]
    congr 1
    · congr 1
      refine RingHom.ext fun a ↦ hφ_L_C a
    · exact congrArg C hφ_L_X
  have hQ_S_roots : ∀ r : Pn.rootSet Ω,
      (Qn.map (HahnSeries.ofPowerSeries ℤ Ω)).IsRoot (HahnSeries.ofPowerSeries ℤ Ω (liftRoot r)) :=
    fun r ↦ by
      have hhom := Polynomial.hom_eval₂ Qn (RingHom.id _)
        (HahnSeries.ofPowerSeries ℤ Ω) (liftRoot r)
      simp only [RingHom.comp_id, eval₂_id] at hhom
      rw [IsRoot.def, eval_map, ← hhom, hlift_root r, map_zero]
  have hlift_inj : Function.Injective (fun r : Pn.rootSet Ω ↦
      HahnSeries.ofPowerSeries ℤ Ω (liftRoot r)) := fun r₁ r₂ heq ↦ by
    have hps := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := Ω) heq
    have hc := congrArg PowerSeries.constantCoeff hps
    rw [hlift_const r₁, hlift_const r₂] at hc
    exact Subtype.ext hc
  have hQ_S_monic : (Qn.map (HahnSeries.ofPowerSeries ℤ Ω)).Monic :=
    hQn_monic.map (HahnSeries.ofPowerSeries ℤ Ω)
  have hQ_S_deg : (Qn.map (HahnSeries.ofPowerSeries ℤ Ω)).natDegree = d ^ n := by
    rw [hQn_monic.natDegree_map,
      show Qn.natDegree = ((f.polyIterate n).map ιPS).natDegree from by simp [Qn],
      hfn_monic.natDegree_map, natDegree_polyIterate,
      show f.natDegree = d by
        rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using NeZero.pos d),
          natDegree_X_pow]]
  have hQ_S_splits : (Qn.map (HahnSeries.ofPowerSeries ℤ Ω)).Splits := by
    rw [splits_iff_card_roots, hQ_S_deg]
    refine le_antisymm
      (hQ_S_deg ▸ Polynomial.card_roots' (Qn.map (HahnSeries.ofPowerSeries ℤ Ω))) ?_
    let imgs : Finset S := (Set.Finite.toFinset (rootSet_finite Pn Ω)).attach.image
      (fun r ↦ HahnSeries.ofPowerSeries ℤ Ω (liftRoot ⟨r.1, (Set.Finite.mem_toFinset _).mp r.2⟩))
    have himgs_sub : imgs.val ⊆ (Qn.map (HahnSeries.ofPowerSeries ℤ Ω)).roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨r, _, rfl⟩ := hx
      exact (mem_roots hQ_S_monic.ne_zero).mpr (hQ_S_roots _)
    have hle_card : imgs.card ≤ (Qn.map (HahnSeries.ofPowerSeries ℤ Ω)).roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset imgs.nodup).mpr himgs_sub)
    have himgs_inj : Function.Injective (fun r : (Set.Finite.toFinset (rootSet_finite Pn Ω)) ↦
        HahnSeries.ofPowerSeries ℤ Ω (liftRoot ⟨r.1, (Set.Finite.mem_toFinset _).mp r.2⟩)) :=
      fun a b hab ↦ Subtype.ext (congrArg (fun x : Pn.rootSet Ω ↦ (x : Ω)) (hlift_inj hab))
    have himgs_card : imgs.card = d ^ n := by
      dsimp only [imgs]
      rw [Finset.card_image_of_injective _ himgs_inj, Finset.card_attach]
      simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using hcard_Pn
    omega
  have hFn_splits_F : ((Fn.map (algebraMap (RatFunc K) F)).map (algebraMap F E)).Splits := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq (RatFunc K) F E]; exact hsplit
  have hEn_sf : IsSplittingField F En (Fn.map (algebraMap (RatFunc K) F)) := by
    have hroot_eq : (Fn.map (algebraMap (RatFunc K) F)).rootSet E = Rn := by
      ext z; simp [Rn]
    have hsf := IntermediateField.adjoin_rootSet_isSplittingField hFn_splits_F
    rwa [hroot_eq] at hsf
  let ι : En →ₐ[F] S := IsSplittingField.lift En (Fn.map (algebraMap (RatFunc K) F))
    (hFn_map_S.symm ▸ hQ_S_splits)
  -- Identify `ι` on `Rn` as a bijection onto `{ofPowerSeries (liftRoot r)}`.
  have hι_mem : ∀ w : Rn, ∃ r : Pn.rootSet Ω,
      ι ⟨w.1, IntermediateField.subset_adjoin F _ w.2⟩ =
        HahnSeries.ofPowerSeries ℤ Ω (liftRoot r) := fun w ↦ by
    have hroot_S : (Qn.map (HahnSeries.ofPowerSeries ℤ Ω)).IsRoot
        (ι ⟨w.1, IntermediateField.subset_adjoin F _ w.2⟩) := by
      rw [← hFn_map_S, IsRoot.def, eval_map, ← aeval_def]
      have hw0 : aeval (⟨w.1, IntermediateField.subset_adjoin F _ w.2⟩ : En)
          (Fn.map (algebraMap (RatFunc K) F)) = 0 := by
        apply Subtype.ext
        change (En.val (aeval ⟨w.1, IntermediateField.subset_adjoin F Rn w.2⟩
          (Fn.map (algebraMap (RatFunc K) F))) : E) = (0 : E)
        rw [← aeval_algHom_apply En.val]
        exact (aeval_map_algebraMap F (w : E) Fn).trans (aeval_eq_zero_of_mem_rootSet w.2)
      rw [aeval_algHom_apply, hw0, map_zero]
    let imgs : Finset S := (Set.Finite.toFinset (rootSet_finite Pn Ω)).attach.image
      (fun r ↦ HahnSeries.ofPowerSeries ℤ Ω (liftRoot ⟨r.1, (Set.Finite.mem_toFinset _).mp r.2⟩))
    have hroots_eq : (Qn.map (HahnSeries.ofPowerSeries ℤ Ω)).roots = imgs.val := by
      have himgs_sub : imgs.val ≤ (Qn.map (HahnSeries.ofPowerSeries ℤ Ω)).roots :=
        (Multiset.le_iff_subset imgs.nodup).mpr fun x hx ↦ by
          rw [Finset.mem_val, Finset.mem_image] at hx
          obtain ⟨r, _, rfl⟩ := hx
          exact (mem_roots hQ_S_monic.ne_zero).mpr (hQ_S_roots _)
      have himgs_inj : Function.Injective
          (fun r : (Set.Finite.toFinset (rootSet_finite Pn Ω)) ↦
            HahnSeries.ofPowerSeries ℤ Ω (liftRoot ⟨r.1, (Set.Finite.mem_toFinset _).mp r.2⟩)) :=
        fun a b hab ↦ Subtype.ext (congrArg (fun x : Pn.rootSet Ω ↦ (x : Ω)) (hlift_inj hab))
      have hcards : imgs.val.card = (Qn.map (HahnSeries.ofPowerSeries ℤ Ω)).roots.card := by
        rw [splits_iff_card_roots.mp hQ_S_splits, hQ_S_deg, Finset.card_val]
        dsimp only [imgs]
        rw [Finset.card_image_of_injective _ himgs_inj, Finset.card_attach]
        simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using hcard_Pn
      exact (Multiset.eq_of_le_of_card_le himgs_sub hcards.ge).symm
    have hmem_imgs : ι ⟨w.1, IntermediateField.subset_adjoin F _ w.2⟩ ∈ imgs := by
      rw [← Finset.mem_val, ← hroots_eq, mem_roots hQ_S_monic.ne_zero]; exact hroot_S
    rw [Finset.mem_image] at hmem_imgs
    obtain ⟨r, _, hr_eq⟩ := hmem_imgs
    exact ⟨⟨r.1, (Set.Finite.mem_toFinset _).mp r.2⟩, hr_eq.symm⟩
  -- Surjectivity of `Rn → Pn.rootSet Ω` via equal finite cardinalities.
  choose toPn htoPn using hι_mem
  have htoPn_inj : Function.Injective toPn := fun w₁ w₂ heq ↦ by
    have h1 := (htoPn w₁).trans ((congrArg (fun r ↦ HahnSeries.ofPowerSeries ℤ Ω (liftRoot r))
      heq).trans (htoPn w₂).symm)
    exact Subtype.ext (congrArg (fun x : En ↦ (x : E)) (ι.injective h1))
  have hcard_Rn : Nat.card Rn = d ^ n :=
    card_rootSet_iteratedPreimagePoly_X_pow_add_C (NeZero.pos d) hdK c n ht hsplit
  have _ : Fintype Rn := Fintype.ofFinite Rn
  have _ : Fintype (Pn.rootSet Ω) := Fintype.ofFinite _
  have htoPn_surj : Function.Surjective toPn :=
    ((Fintype.bijective_iff_injective_and_card toPn).mpr ⟨htoPn_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_Rn, hcard_Pn]⟩).2
  obtain ⟨w_star, hw_star⟩ := htoPn_surj rc
  -- Transitivity of `En ≃ₐ[F] En` on `Rn` from irreducibility over `F`.
  have hirr_F : Irreducible (Fn.map (algebraMap (RatFunc K) F)) :=
    irreducible_iteratedPreimagePoly_over_adjoin_isPrimitiveRoot c hξ n
  have _ : Normal F En := Normal.of_isSplittingField (Fn.map (algebraMap (RatFunc K) F))
  -- Now prove `(d : ℤ) ∣ e w₀` for any `w₀ : Rn`.
  obtain ⟨u, hu⟩ := hpow
  intro w₀
  have hroot_En : ∀ w : Rn, (⟨w.1, IntermediateField.subset_adjoin F _ w.2⟩ : En) ∈
      (Fn.map (algebraMap (RatFunc K) F)).rootSet En := fun w ↦ by
    rw [mem_rootSet_of_ne (Polynomial.map_ne_zero (iteratedPreimagePoly_ne_zero h n ht))]
    apply Subtype.ext
    change (En.val (aeval ⟨w.1, IntermediateField.subset_adjoin F Rn w.2⟩
      (Fn.map (algebraMap (RatFunc K) F))) : E) = (0 : E)
    rw [← aeval_algHom_apply En.val]
    exact (aeval_map_algebraMap F (w : E) Fn).trans (aeval_eq_zero_of_mem_rootSet w.2)
  have _ : Fact (((Fn.map (algebraMap (RatFunc K) F)).map (algebraMap F En)).Splits) :=
    ⟨hEn_sf.splits⟩
  obtain ⟨τ_gal, hτ_gal⟩ := (Polynomial.Gal.galAction_isPretransitive
    (Fn.map (algebraMap (RatFunc K) F)) En hirr_F).exists_smul_eq
      ⟨⟨w₀.1, IntermediateField.subset_adjoin F _ w₀.2⟩, hroot_En w₀⟩
      ⟨⟨w_star.1, IntermediateField.subset_adjoin F _ w_star.2⟩, hroot_En w_star⟩
  obtain ⟨σ, rfl⟩ :=
    Polynomial.Gal.restrict_surjective (Fn.map (algebraMap (RatFunc K) F)) En τ_gal
  have hσ_w₀ : σ ⟨w₀.1, IntermediateField.subset_adjoin F _ w₀.2⟩ =
      ⟨w_star.1, IntermediateField.subset_adjoin F _ w_star.2⟩ := by
    have h1 := congrArg Subtype.val hτ_gal
    change ((Polynomial.Gal.galActionHom (Fn.map (algebraMap (RatFunc K) F)) En
      (Polynomial.Gal.restrict (Fn.map (algebraMap (RatFunc K) F)) En σ)
      ⟨⟨w₀.1, IntermediateField.subset_adjoin F _ w₀.2⟩, hroot_En w₀⟩ : En)) = _ at h1
    rw [Polynomial.Gal.galActionHom_restrict] at h1
    exact h1
  let ψ : En →ₐ[F] S := ι.comp σ.toAlgHom
  let cEn : En := algebraMap F En (algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c))
  have hcEn_val : (cEn : E) = algebraMap K E c :=
    (IsScalarTower.algebraMap_apply K (RatFunc K) E c).symm
  have hψ_c : ψ cEn = HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.C (algebraMap K Ω c)) := by
    rw [ψ.commutes]
    change φ_F (algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c)) = _
    rw [φ_F.commutes]
    exact hφ_L_C c
  -- Lift the equality `hu` inside `En` and apply `ψ` and `Valued.v`.
  have hu_En :
      (∏ w : Rn, (⟨w.1, IntermediateField.subset_adjoin F _ w.2⟩ - cEn : En) ^ (e w)) =
        (u : En) ^ d := by
    apply En.val.injective
    simp only [map_prod, map_zpow₀, map_sub, map_pow, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, IntermediateField.coe_val, hcEn_val]
    convert hu
  have hψ_eq := congrArg (fun x : En ↦ Valued.v (ψ x)) hu_En
  simp only [map_prod, map_zpow₀, map_pow] at hψ_eq
  have hval_factor : ∀ w : Rn,
      Valued.v (ψ (⟨w.1, IntermediateField.subset_adjoin F _ w.2⟩ - cEn)) =
        if w = w₀ then WithZero.exp (-1 : ℤ) else 1 := fun w ↦ by
    have hσw_root : (σ ⟨w.1, IntermediateField.subset_adjoin F _ w.2⟩ : E) ∈ Rn := by
      rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h n ht)]
      have h0 := aeval_eq_zero_of_mem_rootSet (hroot_En w)
      have h1 := congrArg σ.toAlgHom h0
      rw [map_zero, ← aeval_algHom_apply σ.toAlgHom] at h1
      have h2 := congrArg En.val h1
      rw [map_zero, ← aeval_algHom_apply En.val] at h2
      simpa [aeval_map_algebraMap] using h2
    let sw : Rn := ⟨(σ ⟨w.1, IntermediateField.subset_adjoin F _ w.2⟩ : E), hσw_root⟩
    have hψ_sub : ψ (⟨w.1, IntermediateField.subset_adjoin F _ w.2⟩ - cEn) =
        HahnSeries.ofPowerSeries ℤ Ω (liftRoot (toPn sw) - PowerSeries.C (algebraMap K Ω c)) := by
      rw [map_sub, hψ_c, show ψ ⟨w.1, IntermediateField.subset_adjoin F _ w.2⟩ =
        ι ⟨sw.1, IntermediateField.subset_adjoin F _ sw.2⟩ from rfl, htoPn sw, map_sub]
    rw [hψ_sub]
    split_ifs with hww₀
    · have hsw_eq : sw = w_star := by
        rw [Subtype.ext_iff]
        change ((σ ⟨w.1, IntermediateField.subset_adjoin F _ w.2⟩ : En) : E) = w_star.1
        rw [hww₀]
        exact congrArg (fun x : En ↦ (x : E)) hσ_w₀
      rw [hsw_eq, hw_star]
      exact val_ofPowerSeries_eq_exp_neg_one
        (by rw [map_sub, hlift_const rc, PowerSeries.constantCoeff_C, sub_self]) hlift_c_coeff1
    · have hsw_ne : sw ≠ w_star := fun heq ↦ hww₀ <| by
        have h1 : σ ⟨w.1, IntermediateField.subset_adjoin F _ w.2⟩ =
            σ ⟨w₀.1, IntermediateField.subset_adjoin F _ w₀.2⟩ :=
          Subtype.ext ((congrArg Subtype.val heq).trans
            (congrArg (fun x : En ↦ (x : E)) hσ_w₀).symm)
        exact Subtype.ext (congrArg (fun x : En ↦ (x : E)) (σ.injective h1))
      have hto_ne : toPn sw ≠ rc := fun heq ↦ hsw_ne (htoPn_inj (heq.trans hw_star.symm))
      have hc0 : PowerSeries.constantCoeff
          (liftRoot (toPn sw) - PowerSeries.C (algebraMap K Ω c)) ≠ 0 := by
        rw [map_sub, hlift_const, PowerSeries.constantCoeff_C, sub_ne_zero]
        exact fun hval ↦ hto_ne (Subtype.ext hval)
      exact val_ofPowerSeries_eq_one hc0
  simp_rw [hval_factor] at hψ_eq
  rw [Finset.prod_eq_single w₀ (fun w _ hne ↦ by simp [hne])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)] at hψ_eq
  simp only [↓reduceIte] at hψ_eq
  have hψu_ne : ψ (u : En) ≠ 0 := (map_ne_zero_iff ψ ψ.injective).mpr u.ne_zero
  have hvu_ne : Valued.v (ψ (u : En)) ≠ 0 := by simp [hψu_ne]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v (ψ (u : En)) = WithZero.exp m :=
    ⟨WithZero.log _, (WithZero.exp_log hvu_ne).symm⟩
  rw [hm, ← WithZero.exp_zsmul, ← WithZero.exp_nsmul] at hψ_eq
  have hexp := WithZero.exp_injective hψ_eq
  simp only [smul_eq_mul, mul_neg, mul_one, nsmul_eq_mul] at hexp
  exact ⟨-m, by rw [mul_neg, ← hexp, neg_neg]⟩

end SAdicHenselAndKummer

end Polynomial
