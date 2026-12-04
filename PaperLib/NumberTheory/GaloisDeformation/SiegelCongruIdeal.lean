module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Endoscopic-Klingen Congruence Ideals and Symplectic Hecke Splittings on GSp(4)

Commutative-algebraic, Satake-polynomial, and p-adic valuation foundations of Hida (1981), Urban
(2001), Brown (2007), and Berger-Klosin (2020) for GSp(4) endoscopic-Klingen congruence ideals:
1. Hida-Urban orthogonal Hecke splittings, congruence triads, cardinalities, and annihilators.
2. Fiber-product Hecke subrings `T = A ×_C B` and invariance under `R_S ≃+* T_S`.
3. Unramified GSp(4) spinor and standard Satake factorizations and eigenvalue congruences.
4. Algebraic L-value p-adic valuation divisibility `p ^ m ∣ Nat.card C_0` and unit trivialization.
5. Closed ground realizations over `ℤ`, `ℚ`, `ZMod` and hypothesis-sharpness obstructions.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.SiegelCongruIdeal

open Polynomial

/-! ### 1. Hida-Urban Orthogonal Hecke Splitting & Cohomological Congruence Modules -/

/-- Projections from a commutative Hecke algebra `T` onto cuspidal `A` and endoscopic `B`. -/
structure HeckeOrthogonalRing (T A B : Type*) [CommRing T] [CommRing A] [CommRing B] where
  /-- Projection from the ambient Hecke algebra `T` onto the cuspidal quotient `A`. -/
  cuspProj : T →+* A
  /-- Projection from the ambient Hecke algebra `T` onto the endoscopic quotient `B`. -/
  endoProj : T →+* B

section OrthogonalHecke

variable {T A B : Type*} [CommRing T] [CommRing A] [CommRing B]

/-- Extensionality for `HeckeOrthogonalRing`. -/
theorem heckeOrthogonalRing_ext {H₁ H₂ : HeckeOrthogonalRing T A B}
    (h₁ : H₁.cuspProj = H₂.cuspProj) (h₂ : H₁.endoProj = H₂.endoProj) : H₁ = H₂ := by
  cases H₁
  cases H₂
  congr
/-- Reduced Hida-Urban orthogonal Hecke splitting: surjective projections with `ker ⊓ ker = ⊥`. -/
def ValidHeckeSplit (H : HeckeOrthogonalRing T A B) : Prop :=
  Function.Surjective H.cuspProj ∧ Function.Surjective H.endoProj ∧
    RingHom.ker H.cuspProj ⊓ RingHom.ker H.endoProj = ⊥
/-- Dual orthogonal Hecke ring interchanging cuspidal and endoscopic projections. -/
def symmHeckeRing (H : HeckeOrthogonalRing T A B) : HeckeOrthogonalRing T B A :=
  ⟨H.endoProj, H.cuspProj⟩
/-- Cuspidal projection of `symmHeckeRing H`. -/
@[scoped simp] theorem symmHeckeRing_cuspProj (H : HeckeOrthogonalRing T A B) :
    (symmHeckeRing H).cuspProj = H.endoProj := rfl
/-- Endoscopic projection of `symmHeckeRing H`. -/
@[scoped simp] theorem symmHeckeRing_endoProj (H : HeckeOrthogonalRing T A B) :
    (symmHeckeRing H).endoProj = H.cuspProj := rfl
/-- Double symmetry recovers the original `HeckeOrthogonalRing`. -/
theorem symmHeckeRing_involutive (H : HeckeOrthogonalRing T A B) :
    symmHeckeRing (symmHeckeRing H) = H := heckeOrthogonalRing_ext rfl rfl
/-- Symmetry preserves `ValidHeckeSplit`. -/
theorem validHeckeSplit_symm {H : HeckeOrthogonalRing T A B} (hV : ValidHeckeSplit H) :
    ValidHeckeSplit (symmHeckeRing H) := by
  refine ⟨hV.2.1, hV.1, ?_⟩
  change RingHom.ker H.endoProj ⊓ RingHom.ker H.cuspProj = ⊥
  rw [inf_comm]
  exact hV.2.2
/-- Cuspidal kernel ideal `I_Π = ker π_cusp ◁ T`. -/
def cuspKernelIdeal (H : HeckeOrthogonalRing T A B) : Ideal T := RingHom.ker H.cuspProj
/-- Endoscopic kernel ideal `I_endo = ker π_endo ◁ T`. -/
def endoKernelIdeal (H : HeckeOrthogonalRing T A B) : Ideal T := RingHom.ker H.endoProj
/-- Cuspidal congruence ideal `η_Π = π_cusp(I_endo) ◁ A`. -/
def cuspCongruenceIdeal (H : HeckeOrthogonalRing T A B) : Ideal A :=
  Ideal.map H.cuspProj (endoKernelIdeal H)
/-- Endoscopic congruence ideal `η_endo = π_endo(I_Π) ◁ B`. -/
def endoCongruenceIdeal (H : HeckeOrthogonalRing T A B) : Ideal B :=
  Ideal.map H.endoProj (cuspKernelIdeal H)
/-- Cohomological congruence sum ideal `I_Π ⊔ I_endo ◁ T`. -/
def cohomCongruenceIdeal (H : HeckeOrthogonalRing T A B) : Ideal T :=
  cuspKernelIdeal H ⊔ endoKernelIdeal H
/-- Membership in `cuspKernelIdeal H` iff `H.cuspProj t = 0`. -/
@[scoped simp] theorem mem_cuspKernelIdeal_iff (H : HeckeOrthogonalRing T A B) (t : T) :
    t ∈ cuspKernelIdeal H ↔ H.cuspProj t = 0 := RingHom.mem_ker
/-- Membership in `endoKernelIdeal H` iff `H.endoProj t = 0`. -/
@[scoped simp] theorem mem_endoKernelIdeal_iff (H : HeckeOrthogonalRing T A B) (t : T) :
    t ∈ endoKernelIdeal H ↔ H.endoProj t = 0 := RingHom.mem_ker
/-- Under surjective `H.cuspProj`, `a ∈ η_Π` iff `a` lifts to `I_endo`. -/
theorem mem_cuspCongruenceIdeal_iff {H : HeckeOrthogonalRing T A B}
    (hsurj : Function.Surjective H.cuspProj) (a : A) :
    a ∈ cuspCongruenceIdeal H ↔ ∃ x ∈ endoKernelIdeal H, H.cuspProj x = a :=
  Ideal.mem_map_iff_of_surjective H.cuspProj hsurj
/-- Under surjective `H.endoProj`, `b ∈ η_endo` iff `b` lifts to `I_Π`. -/
theorem mem_endoCongruenceIdeal_iff {H : HeckeOrthogonalRing T A B}
    (hsurj : Function.Surjective H.endoProj) (b : B) :
    b ∈ endoCongruenceIdeal H ↔ ∃ x ∈ cuspKernelIdeal H, H.endoProj x = b :=
  Ideal.mem_map_iff_of_surjective H.endoProj hsurj
/-- Preimage of `cuspCongruenceIdeal H` along surjective `H.cuspProj` equals `I_Π ⊔ I_endo`. -/
theorem comap_cuspCongruenceIdeal_eq {H : HeckeOrthogonalRing T A B}
    (hsurj : Function.Surjective H.cuspProj) :
    Ideal.comap H.cuspProj (cuspCongruenceIdeal H) = cohomCongruenceIdeal H := by
  rw [cuspCongruenceIdeal, Ideal.comap_map_of_surjective H.cuspProj hsurj]
  rw [cohomCongruenceIdeal, cuspKernelIdeal, RingHom.ker_eq_comap_bot, sup_comm]
/-- Preimage of `endoCongruenceIdeal H` along surjective `H.endoProj` equals `I_Π ⊔ I_endo`. -/
theorem comap_endoCongruenceIdeal_eq {H : HeckeOrthogonalRing T A B}
    (hsurj : Function.Surjective H.endoProj) :
    Ideal.comap H.endoProj (endoCongruenceIdeal H) = cohomCongruenceIdeal H := by
  rw [endoCongruenceIdeal, Ideal.comap_map_of_surjective H.endoProj hsurj]
  rw [cohomCongruenceIdeal, endoKernelIdeal, RingHom.ker_eq_comap_bot]
/-- Product ring homomorphism `T →+* A × B` combining cuspidal and endoscopic projections. -/
def heckeProdHom (H : HeckeOrthogonalRing T A B) : T →+* A × B :=
  RingHom.prod H.cuspProj H.endoProj
/-- Evaluation of `heckeProdHom H` at `t : T`. -/
@[scoped simp] theorem heckeProdHom_apply (H : HeckeOrthogonalRing T A B) (t : T) :
    heckeProdHom H t = (H.cuspProj t, H.endoProj t) := rfl
/-- Reduced Hecke image subring inside `A × B` cut out by `heckeProdHom H`. -/
def heckeProdSubring (H : HeckeOrthogonalRing T A B) : Subring (A × B) := (heckeProdHom H).range
/-- Every Hecke eigenvalue pair `(H.cuspProj t, H.endoProj t)` lies in `heckeProdSubring H`. -/
theorem mem_heckeProdSubring_self (H : HeckeOrthogonalRing T A B) (t : T) :
    (H.cuspProj t, H.endoProj t) ∈ heckeProdSubring H := ⟨t, rfl⟩
/-- Under `I_Π ⊓ I_endo = ⊥`, `heckeProdHom H : T →+* A × B` is injective. -/
theorem heckeProdHom_injective {H : HeckeOrthogonalRing T A B}
    (hker : RingHom.ker H.cuspProj ⊓ RingHom.ker H.endoProj = ⊥) :
    Function.Injective (heckeProdHom H) := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro t ht
  rw [RingHom.mem_ker, heckeProdHom_apply, Prod.mk_eq_zero] at ht
  have hmem : t ∈ RingHom.ker H.cuspProj ⊓ RingHom.ker H.endoProj := ⟨ht.1, ht.2⟩
  rwa [hker] at hmem
/-- Canonical ring isomorphism `T ≃+* heckeProdSubring H` for a reduced orthogonal splitting. -/
noncomputable def heckeSubringEquiv (H : HeckeOrthogonalRing T A B) (hV : ValidHeckeSplit H) :
    T ≃+* heckeProdSubring H :=
  RingEquiv.ofBijective (heckeProdHom H).rangeRestrict
    ⟨Function.Injective.of_comp (f := Subtype.val) (heckeProdHom_injective hV.2.2),
      (heckeProdHom H).rangeRestrict_surjective⟩
/-- Inverse evaluation of `heckeSubringEquiv H hV` on `(H.cuspProj t, H.endoProj t)`. -/
theorem heckeSubringEquiv_symm_apply (H : HeckeOrthogonalRing T A B) (hV : ValidHeckeSplit H)
    (t : T) :
    (heckeSubringEquiv H hV).symm ⟨(H.cuspProj t, H.endoProj t), mem_heckeProdSubring_self H t⟩ =
      t := (heckeSubringEquiv H hV).symm_apply_apply t
/-- Composite quotient map `T →+* A ⧸ η_Π`. -/
def cuspCongruenceQuotHom (H : HeckeOrthogonalRing T A B) : T →+* A ⧸ cuspCongruenceIdeal H :=
  (Ideal.Quotient.mk (cuspCongruenceIdeal H)).comp H.cuspProj
/-- Composite quotient map `T →+* B ⧸ η_endo`. -/
def endoCongruenceQuotHom (H : HeckeOrthogonalRing T A B) : T →+* B ⧸ endoCongruenceIdeal H :=
  (Ideal.Quotient.mk (endoCongruenceIdeal H)).comp H.endoProj
/-- Kernel of `cuspCongruenceQuotHom H` equals `cohomCongruenceIdeal H` when `cuspProj` surjects. -/
theorem ker_cuspCongruenceQuotHom {H : HeckeOrthogonalRing T A B}
    (hsurj : Function.Surjective H.cuspProj) :
    RingHom.ker (cuspCongruenceQuotHom H) = cohomCongruenceIdeal H := by
  rw [cuspCongruenceQuotHom, ← RingHom.comap_ker, Ideal.mk_ker]
  exact comap_cuspCongruenceIdeal_eq hsurj
/-- Kernel of `endoCongruenceQuotHom H` equals `cohomCongruenceIdeal H` when `endoProj` surjects. -/
theorem ker_endoCongruenceQuotHom {H : HeckeOrthogonalRing T A B}
    (hsurj : Function.Surjective H.endoProj) :
    RingHom.ker (endoCongruenceQuotHom H) = cohomCongruenceIdeal H := by
  rw [endoCongruenceQuotHom, ← RingHom.comap_ker, Ideal.mk_ker]
  exact comap_endoCongruenceIdeal_eq hsurj
/-- Left leg of Hida's congruence isomorphism triad: `T ⧸ (I_Π ⊔ I_endo) ≃+* A ⧸ η_Π`. -/
noncomputable def cohomToCuspEquiv (H : HeckeOrthogonalRing T A B) (hV : ValidHeckeSplit H) :
    (T ⧸ cohomCongruenceIdeal H) ≃+* (A ⧸ cuspCongruenceIdeal H) :=
  (Ideal.quotEquivOfEq (ker_cuspCongruenceQuotHom hV.1).symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hV.1))
/-- Right leg of Hida's congruence isomorphism triad: `T ⧸ (I_Π ⊔ I_endo) ≃+* B ⧸ η_endo`. -/
noncomputable def cohomToEndoEquiv (H : HeckeOrthogonalRing T A B) (hV : ValidHeckeSplit H) :
    (T ⧸ cohomCongruenceIdeal H) ≃+* (B ⧸ endoCongruenceIdeal H) :=
  (Ideal.quotEquivOfEq (ker_endoCongruenceQuotHom hV.2.1).symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hV.2.1))
/-- Hida's canonical congruence ring isomorphism `A ⧸ η_Π ≃+* B ⧸ η_endo`. -/
noncomputable def hidaCongruenceTriadEquiv (H : HeckeOrthogonalRing T A B)
    (hV : ValidHeckeSplit H) : (A ⧸ cuspCongruenceIdeal H) ≃+* (B ⧸ endoCongruenceIdeal H) :=
  (cohomToCuspEquiv H hV).symm.trans (cohomToEndoEquiv H hV)
/-- Evaluation of `cohomToCuspEquiv H hV` on the coset of `t : T`. -/
@[scoped simp] theorem cohomToCuspEquiv_mk (H : HeckeOrthogonalRing T A B)
    (hV : ValidHeckeSplit H) (t : T) :
    cohomToCuspEquiv H hV (Ideal.Quotient.mk (cohomCongruenceIdeal H) t) =
      Ideal.Quotient.mk (cuspCongruenceIdeal H) (H.cuspProj t) := rfl
/-- Evaluation of `cohomToEndoEquiv H hV` on the coset of `t : T`. -/
@[scoped simp] theorem cohomToEndoEquiv_mk (H : HeckeOrthogonalRing T A B)
    (hV : ValidHeckeSplit H) (t : T) :
    cohomToEndoEquiv H hV (Ideal.Quotient.mk (cohomCongruenceIdeal H) t) =
      Ideal.Quotient.mk (endoCongruenceIdeal H) (H.endoProj t) := rfl
/-- Inverse action of `cohomToCuspEquiv H hV` on `H.cuspProj t`. -/
theorem cohomToCuspEquiv_symm_mk (H : HeckeOrthogonalRing T A B) (hV : ValidHeckeSplit H) (t : T) :
    (cohomToCuspEquiv H hV).symm (Ideal.Quotient.mk (cuspCongruenceIdeal H) (H.cuspProj t)) =
      Ideal.Quotient.mk (cohomCongruenceIdeal H) t := by
  apply (cohomToCuspEquiv H hV).injective
  rw [RingEquiv.apply_symm_apply, cohomToCuspEquiv_mk]
/-- Inverse action of `cohomToEndoEquiv H hV` on `H.endoProj t`. -/
theorem cohomToEndoEquiv_symm_mk (H : HeckeOrthogonalRing T A B) (hV : ValidHeckeSplit H) (t : T) :
    (cohomToEndoEquiv H hV).symm (Ideal.Quotient.mk (endoCongruenceIdeal H) (H.endoProj t)) =
      Ideal.Quotient.mk (cohomCongruenceIdeal H) t := by
  apply (cohomToEndoEquiv H hV).injective
  rw [RingEquiv.apply_symm_apply, cohomToEndoEquiv_mk]
/-- `hidaCongruenceTriadEquiv` maps `H.cuspProj t mod η_Π` to `H.endoProj t mod η_endo`. -/
theorem hidaCongruenceTriadEquiv_mk (H : HeckeOrthogonalRing T A B)
    (hV : ValidHeckeSplit H) (t : T) :
    hidaCongruenceTriadEquiv H hV (Ideal.Quotient.mk (cuspCongruenceIdeal H) (H.cuspProj t)) =
      Ideal.Quotient.mk (endoCongruenceIdeal H) (H.endoProj t) := by
  rw [hidaCongruenceTriadEquiv, RingEquiv.trans_apply, cohomToCuspEquiv_symm_mk,
    cohomToEndoEquiv_mk]
/-- Positivity and equality `Nat.card (A ⧸ η_Π) = Nat.card (T ⧸ (I_Π ⊔ I_endo))`. -/
theorem card_cuspQuot_eq_cohomQuot (H : HeckeOrthogonalRing T A B) (hV : ValidHeckeSplit H)
    [Finite (A ⧸ cuspCongruenceIdeal H)] [Finite (T ⧸ cohomCongruenceIdeal H)] :
    0 < Nat.card (A ⧸ cuspCongruenceIdeal H) ∧ 0 < Nat.card (T ⧸ cohomCongruenceIdeal H) ∧
      Nat.card (A ⧸ cuspCongruenceIdeal H) = Nat.card (T ⧸ cohomCongruenceIdeal H) :=
  ⟨Nat.card_pos, Nat.card_pos, Nat.card_congr (cohomToCuspEquiv H hV).symm.toEquiv⟩
/-- Positivity and equality `Nat.card (B ⧸ η_endo) = Nat.card (T ⧸ (I_Π ⊔ I_endo))`. -/
theorem card_endoQuot_eq_cohomQuot (H : HeckeOrthogonalRing T A B) (hV : ValidHeckeSplit H)
    [Finite (B ⧸ endoCongruenceIdeal H)] [Finite (T ⧸ cohomCongruenceIdeal H)] :
    0 < Nat.card (B ⧸ endoCongruenceIdeal H) ∧ 0 < Nat.card (T ⧸ cohomCongruenceIdeal H) ∧
      Nat.card (B ⧸ endoCongruenceIdeal H) = Nat.card (T ⧸ cohomCongruenceIdeal H) :=
  ⟨Nat.card_pos, Nat.card_pos, Nat.card_congr (cohomToEndoEquiv H hV).symm.toEquiv⟩
/-- Positivity and equality `Nat.card (A ⧸ η_Π) = Nat.card (B ⧸ η_endo)`. -/
theorem card_cuspQuot_eq_endoQuot (H : HeckeOrthogonalRing T A B) (hV : ValidHeckeSplit H)
    [Finite (A ⧸ cuspCongruenceIdeal H)] [Finite (B ⧸ endoCongruenceIdeal H)] :
    0 < Nat.card (A ⧸ cuspCongruenceIdeal H) ∧ 0 < Nat.card (B ⧸ endoCongruenceIdeal H) ∧
      Nat.card (A ⧸ cuspCongruenceIdeal H) = Nat.card (B ⧸ endoCongruenceIdeal H) :=
  ⟨Nat.card_pos, Nat.card_pos, Nat.card_congr (hidaCongruenceTriadEquiv H hV).toEquiv⟩
/-- Under `I_Π ⊓ I_endo = ⊥`, `I_endo` is contained in `(I_Π).annihilator`. -/
theorem endoKernel_le_annihilator_cusp {H : HeckeOrthogonalRing T A B}
    (hker : cuspKernelIdeal H ⊓ endoKernelIdeal H = ⊥) :
    endoKernelIdeal H ≤ (cuspKernelIdeal H).annihilator := by
  intro x hx
  rw [Submodule.mem_annihilator]
  intro y hy
  rw [smul_eq_mul]
  have hmem : x * y ∈ cuspKernelIdeal H ⊓ endoKernelIdeal H :=
    ⟨Ideal.mul_mem_left (cuspKernelIdeal H) x hy, Ideal.mul_mem_right y (endoKernelIdeal H) hx⟩
  rwa [hker, Submodule.mem_bot] at hmem
/-- Under `I_Π ⊓ I_endo = ⊥`, `I_Π` is contained in `(I_endo).annihilator`. -/
theorem cuspKernel_le_annihilator_endo {H : HeckeOrthogonalRing T A B}
    (hker : cuspKernelIdeal H ⊓ endoKernelIdeal H = ⊥) :
    cuspKernelIdeal H ≤ (endoKernelIdeal H).annihilator := by
  intro x hx
  rw [Submodule.mem_annihilator]
  intro y hy
  rw [smul_eq_mul]
  have hmem : x * y ∈ cuspKernelIdeal H ⊓ endoKernelIdeal H :=
    ⟨Ideal.mul_mem_right y (cuspKernelIdeal H) hx, Ideal.mul_mem_left (endoKernelIdeal H) x hy⟩
  rwa [hker, Submodule.mem_bot] at hmem
/-- Criterion for `Ann_T(I_Π) = I_endo`: holds iff `(η_endo).annihilator = ⊥` in `B`. -/
theorem annihilator_cuspKernel_eq_iff {H : HeckeOrthogonalRing T A B} (hV : ValidHeckeSplit H) :
    (cuspKernelIdeal H).annihilator = endoKernelIdeal H ↔
      (endoCongruenceIdeal H).annihilator = ⊥ := by
  have hker : cuspKernelIdeal H ⊓ endoKernelIdeal H = ⊥ := hV.2.2
  constructor
  · intro hann
    rw [eq_bot_iff]
    intro b hb
    obtain ⟨t, rfl⟩ := hV.2.1 b
    rw [Submodule.mem_annihilator] at hb
    have ht : t ∈ (cuspKernelIdeal H).annihilator := by
      rw [Submodule.mem_annihilator]
      intro y hy
      rw [smul_eq_mul]
      have hy_e : H.endoProj y ∈ endoCongruenceIdeal H := Ideal.mem_map_of_mem H.endoProj hy
      have hprod : t * y ∈ endoKernelIdeal H := by
        rw [mem_endoKernelIdeal_iff, map_mul, ← smul_eq_mul]
        exact hb (H.endoProj y) hy_e
      have hboth : t * y ∈ cuspKernelIdeal H ⊓ endoKernelIdeal H :=
        ⟨Ideal.mul_mem_left (cuspKernelIdeal H) t hy, hprod⟩
      rwa [hker, Submodule.mem_bot] at hboth
    rw [hann, mem_endoKernelIdeal_iff] at ht
    rwa [Submodule.mem_bot]
  · intro hbot
    refine le_antisymm ?_ (endoKernel_le_annihilator_cusp hker)
    intro t ht
    rw [Submodule.mem_annihilator] at ht
    have hb : H.endoProj t ∈ (endoCongruenceIdeal H).annihilator := by
      rw [Submodule.mem_annihilator]
      intro b hb_mem
      obtain ⟨y, hy, rfl⟩ := (mem_endoCongruenceIdeal_iff hV.2.1 b).mp hb_mem
      rw [smul_eq_mul, ← map_mul, ← smul_eq_mul, ht y hy, map_zero]
    rwa [hbot, Submodule.mem_bot] at hb
/-- Dual criterion for `Ann_T(I_endo) = I_Π`: holds iff `(η_Π).annihilator = ⊥` in `A`. -/
theorem annihilator_endoKernel_eq_iff {H : HeckeOrthogonalRing T A B} (hV : ValidHeckeSplit H) :
    (endoKernelIdeal H).annihilator = cuspKernelIdeal H ↔
      (cuspCongruenceIdeal H).annihilator = ⊥ :=
  annihilator_cuspKernel_eq_iff (validHeckeSplit_symm hV)
/-- Over domains `A` and `B`, `η_Π ≠ ⊥` and `η_endo ≠ ⊥` force mutual annihilator duality. -/
theorem annihilator_duality_of_domain [IsDomain A] [IsDomain B]
    {H : HeckeOrthogonalRing T A B} (hV : ValidHeckeSplit H)
    (hcusp : cuspCongruenceIdeal H ≠ ⊥) (hendo : endoCongruenceIdeal H ≠ ⊥) :
    (cuspKernelIdeal H).annihilator = endoKernelIdeal H ∧
      (endoKernelIdeal H).annihilator = cuspKernelIdeal H := by
  constructor
  · rw [annihilator_cuspKernel_eq_iff hV, eq_bot_iff]
    intro b hb
    rw [Submodule.mem_annihilator] at hb
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hendo
    have hmul : b * x = 0 := by
      rw [← smul_eq_mul]
      exact hb x hx_mem
    exact (mul_eq_zero.mp hmul).elim
      (fun h0 => h0 ▸ Submodule.zero_mem ⊥) (fun hx0 => (hx_ne hx0).elim)
  · rw [annihilator_endoKernel_eq_iff hV, eq_bot_iff]
    intro a ha
    rw [Submodule.mem_annihilator] at ha
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcusp
    have hmul : a * x = 0 := by
      rw [← smul_eq_mul]
      exact ha x hx_mem
    exact (mul_eq_zero.mp hmul).elim
      (fun h0 => h0 ▸ Submodule.zero_mem ⊥) (fun hx0 => (hx_ne hx0).elim)

end OrthogonalHecke

/-! ### 2. Fiber-Product Hecke Algebras & Deformation-to-Hecke Congruence Identification -/

/-- Congruence gluing augmentations `q_A : A →+* C` and `q_B : B →+* C` onto a quotient ring `C`. -/
structure FiberCongruenceAlgebra (A B C : Type*) [CommRing A] [CommRing B] [CommRing C] where
  /-- Cuspidal congruence augmentation `q_A : A →+* C`. -/
  cuspAug : A →+* C
  /-- Endoscopic congruence augmentation `q_B : B →+* C`. -/
  endoAug : B →+* C

section FiberAlgebra

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- Extensionality for `FiberCongruenceAlgebra`. -/
theorem fiberCongruenceAlgebra_ext {F₁ F₂ : FiberCongruenceAlgebra A B C}
    (h₁ : F₁.cuspAug = F₂.cuspAug) (h₂ : F₁.endoAug = F₂.endoAug) : F₁ = F₂ := by
  cases F₁
  cases F₂
  congr
/-- Validity predicate requiring both `cuspAug` and `endoAug` to be surjective. -/
def ValidFiberCongruence (F : FiberCongruenceAlgebra A B C) : Prop :=
  Function.Surjective F.cuspAug ∧ Function.Surjective F.endoAug
/-- Concrete fiber-product Hecke subring `T = {(a, b) ∈ A × B | q_A(a) = q_B(b)} ≤ A × B`. -/
def fiberHeckeSubring (F : FiberCongruenceAlgebra A B C) : Subring (A × B) where
  carrier := {p : A × B | F.cuspAug p.1 = F.endoAug p.2}
  mul_mem' {x y} hx hy :=
    ((map_mul F.cuspAug x.1 y.1).trans (congrArg₂ (· * ·) hx hy)).trans
      (map_mul F.endoAug x.2 y.2).symm
  one_mem' := (map_one F.cuspAug).trans (map_one F.endoAug).symm
  add_mem' {x y} hx hy :=
    ((map_add F.cuspAug x.1 y.1).trans (congrArg₂ (· + ·) hx hy)).trans
      (map_add F.endoAug x.2 y.2).symm
  zero_mem' := (map_zero F.cuspAug).trans (map_zero F.endoAug).symm
  neg_mem' {x} hx :=
    ((map_neg F.cuspAug x.1).trans (congrArg Neg.neg hx)).trans (map_neg F.endoAug x.2).symm
/-- Membership in `fiberHeckeSubring F` iff `F.cuspAug p.1 = F.endoAug p.2`. -/
@[scoped simp] theorem mem_fiberHeckeSubring_iff (F : FiberCongruenceAlgebra A B C) (p : A × B) :
    p ∈ fiberHeckeSubring F ↔ F.cuspAug p.1 = F.endoAug p.2 := Iff.rfl
/-- Canonical `HeckeOrthogonalRing` attached to `fiberHeckeSubring F`. -/
def fiberOrthogonalRing (F : FiberCongruenceAlgebra A B C) :
    HeckeOrthogonalRing (fiberHeckeSubring F) A B :=
  ⟨(RingHom.fst A B).comp (fiberHeckeSubring F).subtype,
    (RingHom.snd A B).comp (fiberHeckeSubring F).subtype⟩
/-- Cuspidal projection of `fiberOrthogonalRing F`. -/
@[scoped simp] theorem fiberOrthogonalRing_cuspProj (F : FiberCongruenceAlgebra A B C)
    (x : fiberHeckeSubring F) : (fiberOrthogonalRing F).cuspProj x = x.1.1 := rfl
/-- Endoscopic projection of `fiberOrthogonalRing F`. -/
@[scoped simp] theorem fiberOrthogonalRing_endoProj (F : FiberCongruenceAlgebra A B C)
    (x : fiberHeckeSubring F) : (fiberOrthogonalRing F).endoProj x = x.1.2 := rfl
/-- Surjectivity of `F.endoAug` implies surjectivity of `(fiberOrthogonalRing F).cuspProj`. -/
theorem fiber_cuspProj_surjective {F : FiberCongruenceAlgebra A B C}
    (hB : Function.Surjective F.endoAug) :
    Function.Surjective (fiberOrthogonalRing F).cuspProj := fun a =>
  let ⟨b, hb⟩ := hB (F.cuspAug a)
  ⟨⟨(a, b), hb.symm⟩, rfl⟩
/-- Surjectivity of `F.cuspAug` implies surjectivity of `(fiberOrthogonalRing F).endoProj`. -/
theorem fiber_endoProj_surjective {F : FiberCongruenceAlgebra A B C}
    (hA : Function.Surjective F.cuspAug) :
    Function.Surjective (fiberOrthogonalRing F).endoProj := fun b =>
  let ⟨a, ha⟩ := hA (F.endoAug b)
  ⟨⟨(a, b), ha⟩, rfl⟩
/-- Unconditional kernel orthogonality `I_Π ⊓ I_endo = ⊥` in `fiberOrthogonalRing F`. -/
theorem fiber_kernels_inf_eq_bot (F : FiberCongruenceAlgebra A B C) :
    cuspKernelIdeal (fiberOrthogonalRing F) ⊓ endoKernelIdeal (fiberOrthogonalRing F) = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨⟨a, b⟩, hab⟩ ⟨h₁, h₂⟩
  change (fiberOrthogonalRing F).cuspProj ⟨(a, b), hab⟩ = 0 at h₁
  change (fiberOrthogonalRing F).endoProj ⟨(a, b), hab⟩ = 0 at h₂
  rw [Submodule.mem_bot]
  ext
  · exact h₁
  · exact h₂
/-- Every `ValidFiberCongruence F` yields `ValidHeckeSplit (fiberOrthogonalRing F)`. -/
theorem validHeckeSplit_fiber {F : FiberCongruenceAlgebra A B C} (hF : ValidFiberCongruence F) :
    ValidHeckeSplit (fiberOrthogonalRing F) :=
  ⟨fiber_cuspProj_surjective hF.2, fiber_endoProj_surjective hF.1, fiber_kernels_inf_eq_bot F⟩
/-- In `fiberOrthogonalRing F`, `cuspCongruenceIdeal` equals `RingHom.ker F.cuspAug`. -/
theorem cuspCongruenceIdeal_fiber_eq_ker (F : FiberCongruenceAlgebra A B C) :
    cuspCongruenceIdeal (fiberOrthogonalRing F) = RingHom.ker F.cuspAug := by
  apply le_antisymm
  · rw [cuspCongruenceIdeal, Ideal.map_le_iff_le_comap]
    rintro ⟨⟨a, b⟩, hab⟩ hx
    change b = 0 at hx
    change F.cuspAug a = 0
    have hab_eq : F.cuspAug a = F.endoAug b := hab
    rwa [hx, map_zero] at hab_eq
  · intro a ha
    rw [RingHom.mem_ker] at ha
    have hmem : ((a, (0 : B)) : A × B) ∈ fiberHeckeSubring F := by
      rw [mem_fiberHeckeSubring_iff, ha, map_zero]
    have hx_e : (⟨(a, 0), hmem⟩ : fiberHeckeSubring F) ∈ endoKernelIdeal (fiberOrthogonalRing F) :=
      (mem_endoKernelIdeal_iff (fiberOrthogonalRing F) ⟨(a, 0), hmem⟩).mpr rfl
    exact Ideal.mem_map_of_mem (fiberOrthogonalRing F).cuspProj hx_e
/-- In `fiberOrthogonalRing F`, `endoCongruenceIdeal` equals `RingHom.ker F.endoAug`. -/
theorem endoCongruenceIdeal_fiber_eq_ker (F : FiberCongruenceAlgebra A B C) :
    endoCongruenceIdeal (fiberOrthogonalRing F) = RingHom.ker F.endoAug := by
  apply le_antisymm
  · rw [endoCongruenceIdeal, Ideal.map_le_iff_le_comap]
    rintro ⟨⟨a, b⟩, hab⟩ hx
    change a = 0 at hx
    change F.endoAug b = 0
    have hab_eq : F.cuspAug a = F.endoAug b := hab
    rw [hx, map_zero] at hab_eq
    exact hab_eq.symm
  · intro b hb
    rw [RingHom.mem_ker] at hb
    have hmem : (((0 : A), b) : A × B) ∈ fiberHeckeSubring F := by
      rw [mem_fiberHeckeSubring_iff, map_zero, hb]
    have hx_c : (⟨(0, b), hmem⟩ : fiberHeckeSubring F) ∈ cuspKernelIdeal (fiberOrthogonalRing F) :=
      (mem_cuspKernelIdeal_iff (fiberOrthogonalRing F) ⟨(0, b), hmem⟩).mpr rfl
    exact Ideal.mem_map_of_mem (fiberOrthogonalRing F).endoProj hx_c
/-- Canonical congruence homomorphism `fiberHeckeSubring F →+* C` sending `(a, b) ↦ q_A(a)`. -/
def fiberGlueHom (F : FiberCongruenceAlgebra A B C) : fiberHeckeSubring F →+* C :=
  F.cuspAug.comp (fiberOrthogonalRing F).cuspProj
/-- Evaluation of `fiberGlueHom F` on the cuspidal coordinate. -/
@[scoped simp] theorem fiberGlueHom_apply (F : FiberCongruenceAlgebra A B C)
    (x : fiberHeckeSubring F) : fiberGlueHom F x = F.cuspAug x.1.1 := rfl
/-- Compatibility of `fiberGlueHom F` with `F.endoAug`. -/
theorem fiberGlueHom_eq_endoAug (F : FiberCongruenceAlgebra A B C) (x : fiberHeckeSubring F) :
    fiberGlueHom F x = F.endoAug x.1.2 := x.2
/-- `RingHom.ker (fiberGlueHom F)` unconditionally equals `cohomCongruenceIdeal`. -/
theorem ker_fiberGlueHom_eq_cohom (F : FiberCongruenceAlgebra A B C) :
    RingHom.ker (fiberGlueHom F) = cohomCongruenceIdeal (fiberOrthogonalRing F) := by
  apply le_antisymm
  · rintro ⟨⟨a, b⟩, hab⟩ hx
    rw [RingHom.mem_ker, fiberGlueHom_apply] at hx
    have hl : (((0 : A), b) : A × B) ∈ fiberHeckeSubring F := by
      rw [mem_fiberHeckeSubring_iff, map_zero, hab.symm.trans hx]
    have hr : ((a, (0 : B)) : A × B) ∈ fiberHeckeSubring F := by
      rw [mem_fiberHeckeSubring_iff, hx, map_zero]
    let u : fiberHeckeSubring F := ⟨(0, b), hl⟩
    let v : fiberHeckeSubring F := ⟨(a, 0), hr⟩
    have hu : u ∈ cuspKernelIdeal (fiberOrthogonalRing F) := mem_cuspKernelIdeal_iff _ u |>.mpr rfl
    have hv : v ∈ endoKernelIdeal (fiberOrthogonalRing F) := mem_endoKernelIdeal_iff _ v |>.mpr rfl
    have hsum : (⟨(a, b), hab⟩ : fiberHeckeSubring F) = u + v := by
      ext
      · simp [u, v]
      · simp [u, v]
    rw [hsum, cohomCongruenceIdeal]
    exact Submodule.add_mem_sup hu hv
  · rw [cohomCongruenceIdeal, sup_le_iff]
    constructor
    · rintro ⟨⟨a, b⟩, hab⟩ hx
      rw [mem_cuspKernelIdeal_iff, fiberOrthogonalRing_cuspProj] at hx
      rw [RingHom.mem_ker, fiberGlueHom_apply, hx, map_zero]
    · rintro ⟨⟨a, b⟩, hab⟩ hx
      rw [mem_endoKernelIdeal_iff, fiberOrthogonalRing_endoProj] at hx
      rw [RingHom.mem_ker, fiberGlueHom_eq_endoAug, hx, map_zero]
/-- Under `ValidFiberCongruence F`, `fiberGlueHom F` is surjective. -/
theorem fiberGlueHom_surjective {F : FiberCongruenceAlgebra A B C} (hF : ValidFiberCongruence F) :
    Function.Surjective (fiberGlueHom F) := fun c =>
  let ⟨a, ha⟩ := hF.1 c
  let ⟨b, hb⟩ := hF.2 c
  ⟨⟨(a, b), ha.trans hb.symm⟩, ha⟩
/-- Canonical isomorphism `T ⧸ (I_Π ⊔ I_endo) ≃+* C` for a fiber-product Hecke algebra. -/
noncomputable def fiberCohomEquivGlue (F : FiberCongruenceAlgebra A B C)
    (hF : ValidFiberCongruence F) :
    (fiberHeckeSubring F ⧸ cohomCongruenceIdeal (fiberOrthogonalRing F)) ≃+* C :=
  (Ideal.quotEquivOfEq (ker_fiberGlueHom_eq_cohom F).symm).trans
    (RingHom.quotientKerEquivOfSurjective (fiberGlueHom_surjective hF))
/-- `fiberCohomEquivGlue F hF` agrees with `F.endoAug` on the endoscopic coordinate. -/
theorem fiberCohomEquivGlue_eq_endo (F : FiberCongruenceAlgebra A B C)
    (hF : ValidFiberCongruence F) (x : fiberHeckeSubring F) :
    fiberCohomEquivGlue F hF
        (Ideal.Quotient.mk (cohomCongruenceIdeal (fiberOrthogonalRing F)) x) =
      F.endoAug x.1.2 := x.2

end FiberAlgebra

section FiberSpecializations

/-- Fiber congruence algebra over `R` glued modulo `Ideal.span {ϖ ^ m}`. -/
def spanPowFiberAlgebra (R : Type*) [CommRing R] (ϖ : R) (m : ℕ) :
    FiberCongruenceAlgebra R R (R ⧸ Ideal.span {ϖ ^ m}) :=
  ⟨Ideal.Quotient.mk (Ideal.span {ϖ ^ m}), Ideal.Quotient.mk (Ideal.span {ϖ ^ m})⟩
/-- `spanPowFiberAlgebra R ϖ m` satisfies `ValidFiberCongruence`. -/
theorem validFiberCongruence_spanPow (R : Type*) [CommRing R] (ϖ : R) (m : ℕ) :
    ValidFiberCongruence (spanPowFiberAlgebra R ϖ m) :=
  ⟨Ideal.Quotient.mk_surjective, Ideal.Quotient.mk_surjective⟩
/-- Cuspidal congruence ideal of `spanPowFiberAlgebra R ϖ m` equals `Ideal.span {ϖ ^ m}`. -/
theorem cuspCongruenceIdeal_spanPow (R : Type*) [CommRing R] (ϖ : R) (m : ℕ) :
    cuspCongruenceIdeal (fiberOrthogonalRing (spanPowFiberAlgebra R ϖ m)) =
      Ideal.span {ϖ ^ m} := by
  rw [cuspCongruenceIdeal_fiber_eq_ker]
  exact Ideal.mk_ker
/-- Canonical isomorphism from the congruence module of `spanPowFiberAlgebra` to `R ⧸ (ϖ ^ m)`. -/
noncomputable def spanPowCohomEquiv (R : Type*) [CommRing R] (ϖ : R) (m : ℕ) :
    (fiberHeckeSubring (spanPowFiberAlgebra R ϖ m) ⧸
      cohomCongruenceIdeal (fiberOrthogonalRing (spanPowFiberAlgebra R ϖ m))) ≃+*
      (R ⧸ Ideal.span {ϖ ^ m}) :=
  fiberCohomEquivGlue (spanPowFiberAlgebra R ϖ m) (validFiberCongruence_spanPow R ϖ m)
/-- Inverse of `spanPowCohomEquiv R ϖ m` sends `r mod ϖ^m` to the diagonal pair `(r, r)`. -/
theorem spanPowCohomEquiv_symm_mk (R : Type*) [CommRing R] (ϖ : R) (m : ℕ) (r : R) :
    (spanPowCohomEquiv R ϖ m).symm (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) r) =
      Ideal.Quotient.mk (cohomCongruenceIdeal (fiberOrthogonalRing (spanPowFiberAlgebra R ϖ m)))
        ⟨(r, r), rfl⟩ := by
  apply (spanPowCohomEquiv R ϖ m).injective
  rw [RingEquiv.apply_symm_apply]
  rfl
/-- Arithmetic fiber-product algebra `{(a, b) ∈ ℤ × ℤ | a ≡ b (mod p ^ m)}` (`2 ≤ p`, `1 ≤ m`). -/
def intModPowFiberAlgebra (p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    FiberCongruenceAlgebra ℤ ℤ (ZMod (p ^ m)) where
  cuspAug := Int.castRingHom
    (ZMod (⟨p ^ m, le_trans hp (Nat.le_self_pow (Nat.ne_of_gt hm) p)⟩ : {n : ℕ // 2 ≤ n}).1)
  endoAug := Int.castRingHom
    (ZMod (⟨p ^ m, le_trans hp (Nat.le_self_pow (Nat.ne_of_gt hm) p)⟩ : {n : ℕ // 2 ≤ n}).1)
/-- `intModPowFiberAlgebra p m hp hm` satisfies `ValidFiberCongruence`. -/
theorem validFiberCongruence_intModPow (p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    ValidFiberCongruence (intModPowFiberAlgebra p m hp hm) :=
  ⟨ZMod.intCast_surjective, ZMod.intCast_surjective⟩
/-- Canonical isomorphism from `C_0(intModPowFiberAlgebra)` to `ZMod (p ^ m)`. -/
noncomputable def intModPowCohomEquiv (p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    (fiberHeckeSubring (intModPowFiberAlgebra p m hp hm) ⧸
      cohomCongruenceIdeal (fiberOrthogonalRing (intModPowFiberAlgebra p m hp hm))) ≃+*
      ZMod (p ^ m) :=
  fiberCohomEquivGlue (intModPowFiberAlgebra p m hp hm) (validFiberCongruence_intModPow p m hp hm)
/-- Inverse of `intModPowCohomEquiv` lifts `(z : ZMod (p ^ m))` to the diagonal pair `(z, z)`. -/
theorem intModPowCohomEquiv_symm_cast (p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m) (z : ℤ) :
    (intModPowCohomEquiv p m hp hm).symm (z : ZMod (p ^ m)) =
      Ideal.Quotient.mk
        (cohomCongruenceIdeal (fiberOrthogonalRing (intModPowFiberAlgebra p m hp hm)))
        ⟨(z, z), rfl⟩ := by
  apply (intModPowCohomEquiv p m hp hm).injective
  rw [RingEquiv.apply_symm_apply]
  rfl
/-- Positivity and exact cardinality `p ^ m` of `C_0(intModPowFiberAlgebra p m hp hm)`. -/
theorem card_intModPowCohom (p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m)
    [Finite (fiberHeckeSubring (intModPowFiberAlgebra p m hp hm) ⧸
      cohomCongruenceIdeal (fiberOrthogonalRing (intModPowFiberAlgebra p m hp hm)))] :
    0 < Nat.card (fiberHeckeSubring (intModPowFiberAlgebra p m hp hm) ⧸
      cohomCongruenceIdeal (fiberOrthogonalRing (intModPowFiberAlgebra p m hp hm))) ∧
    Nat.card (fiberHeckeSubring (intModPowFiberAlgebra p m hp hm) ⧸
      cohomCongruenceIdeal (fiberOrthogonalRing (intModPowFiberAlgebra p m hp hm))) = p ^ m := by
  refine ⟨Nat.card_pos, ?_⟩
  have hne : NeZero (p ^ m) := ⟨Nat.ne_of_gt (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) hp))⟩
  rw [Nat.card_congr (intModPowCohomEquiv p m hp hm).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

end FiberSpecializations

section DeformationInvariance

variable {R_S T_S A B : Type*} [CommRing R_S] [CommRing T_S] [CommRing A] [CommRing B]

/-- Pullback of `H : HeckeOrthogonalRing T_S A B` along `φ : R_S ≃+* T_S`. -/
def pullbackDeformationRing (φ : R_S ≃+* T_S) (H : HeckeOrthogonalRing T_S A B) :
    HeckeOrthogonalRing R_S A B := ⟨H.cuspProj.comp φ.toRingHom, H.endoProj.comp φ.toRingHom⟩
/-- Cuspidal projection of `pullbackDeformationRing φ H`. -/
@[scoped simp] theorem pullbackDeformationRing_cusp (φ : R_S ≃+* T_S)
    (H : HeckeOrthogonalRing T_S A B) (r : R_S) :
    (pullbackDeformationRing φ H).cuspProj r = H.cuspProj (φ r) := rfl
/-- Endoscopic projection of `pullbackDeformationRing φ H`. -/
@[scoped simp] theorem pullbackDeformationRing_endo (φ : R_S ≃+* T_S)
    (H : HeckeOrthogonalRing T_S A B) (r : R_S) :
    (pullbackDeformationRing φ H).endoProj r = H.endoProj (φ r) := rfl
/-- Transport of `ValidHeckeSplit` across `φ : R_S ≃+* T_S`. -/
theorem validHeckeSplit_pullback (φ : R_S ≃+* T_S) {H : HeckeOrthogonalRing T_S A B}
    (hV : ValidHeckeSplit H) : ValidHeckeSplit (pullbackDeformationRing φ H) := by
  refine ⟨hV.1.comp φ.surjective, hV.2.1.comp φ.surjective, ?_⟩
  rw [eq_bot_iff]
  intro r ⟨h₁, h₂⟩
  have hmem : φ r ∈ RingHom.ker H.cuspProj ⊓ RingHom.ker H.endoProj := ⟨h₁, h₂⟩
  rw [hV.2.2, Submodule.mem_bot] at hmem
  exact (Submodule.mem_bot R_S).mpr (φ.injective (hmem.trans (map_zero φ).symm))
/-- Image of `cuspKernelIdeal` of `pullbackDeformationRing φ H` under `φ` is `cuspKernelIdeal H`. -/
theorem map_cuspKernel_pullback (φ : R_S ≃+* T_S) (H : HeckeOrthogonalRing T_S A B) :
    Ideal.map φ.toRingHom (cuspKernelIdeal (pullbackDeformationRing φ H)) = cuspKernelIdeal H := by
  ext t
  rw [Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective]
  refine ⟨fun ⟨r, hr, hrt⟩ => ?_, fun ht => ⟨φ.symm t, ?_, φ.apply_symm_apply t⟩⟩
  · subst hrt
    rwa [mem_cuspKernelIdeal_iff, pullbackDeformationRing_cusp] at hr
  · rwa [mem_cuspKernelIdeal_iff, pullbackDeformationRing_cusp, φ.apply_symm_apply]
/-- Image of `endoKernelIdeal` of `pullbackDeformationRing φ H` under `φ` is `endoKernelIdeal H`. -/
theorem map_endoKernel_pullback (φ : R_S ≃+* T_S) (H : HeckeOrthogonalRing T_S A B) :
    Ideal.map φ.toRingHom (endoKernelIdeal (pullbackDeformationRing φ H)) = endoKernelIdeal H := by
  ext t
  rw [Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective]
  refine ⟨fun ⟨r, hr, hrt⟩ => ?_, fun ht => ⟨φ.symm t, ?_, φ.apply_symm_apply t⟩⟩
  · subst hrt
    rwa [mem_endoKernelIdeal_iff, pullbackDeformationRing_endo] at hr
  · rwa [mem_endoKernelIdeal_iff, pullbackDeformationRing_endo, φ.apply_symm_apply]
/-- Exact equality between the deformation congruence ideal on `R_S` and `η_Π ◁ A`. -/
theorem cuspCongruenceIdeal_pullback_eq (φ : R_S ≃+* T_S) (H : HeckeOrthogonalRing T_S A B) :
    cuspCongruenceIdeal (pullbackDeformationRing φ H) = cuspCongruenceIdeal H := by
  change Ideal.map (H.cuspProj.comp φ.toRingHom)
      (endoKernelIdeal (pullbackDeformationRing φ H)) = cuspCongruenceIdeal H
  rw [← Ideal.map_map, map_endoKernel_pullback, cuspCongruenceIdeal]
/-- Exact equality between the endoscopic deformation congruence ideal on `R_S` and `η_endo ◁ B`. -/
theorem endoCongruenceIdeal_pullback_eq (φ : R_S ≃+* T_S) (H : HeckeOrthogonalRing T_S A B) :
    endoCongruenceIdeal (pullbackDeformationRing φ H) = endoCongruenceIdeal H := by
  change Ideal.map (H.endoProj.comp φ.toRingHom)
      (cuspKernelIdeal (pullbackDeformationRing φ H)) = endoCongruenceIdeal H
  rw [← Ideal.map_map, map_cuspKernel_pullback, endoCongruenceIdeal]
/-- Canonical isomorphism between the deformation and Hecke cohomological congruence modules. -/
def deformationCohomEquiv (φ : R_S ≃+* T_S) (H : HeckeOrthogonalRing T_S A B) :
    (R_S ⧸ cohomCongruenceIdeal (pullbackDeformationRing φ H)) ≃+*
      (T_S ⧸ cohomCongruenceIdeal H) :=
  Ideal.quotientEquiv (cohomCongruenceIdeal (pullbackDeformationRing φ H))
    (cohomCongruenceIdeal H) φ (by
      have hmap : Ideal.map φ.toRingHom (cohomCongruenceIdeal (pullbackDeformationRing φ H)) =
          cohomCongruenceIdeal H := by
        rw [cohomCongruenceIdeal, Ideal.map_sup, map_cuspKernel_pullback, map_endoKernel_pullback]
        rfl
      exact hmap.symm)
/-- Inverse of `deformationCohomEquiv φ H` acts via `φ.symm` on quotient cosets. -/
theorem deformationCohomEquiv_symm_mk (φ : R_S ≃+* T_S) (H : HeckeOrthogonalRing T_S A B)
    (t : T_S) :
    (deformationCohomEquiv φ H).symm (Ideal.Quotient.mk (cohomCongruenceIdeal H) t) =
      Ideal.Quotient.mk (cohomCongruenceIdeal (pullbackDeformationRing φ H)) (φ.symm t) := by
  apply (deformationCohomEquiv φ H).injective
  rw [RingEquiv.apply_symm_apply]
  change Ideal.Quotient.mk (cohomCongruenceIdeal H) t =
    Ideal.Quotient.mk (cohomCongruenceIdeal H) (φ (φ.symm t))
  rw [φ.apply_symm_apply]
/-- Preservation of mutual annihilator self-duality on `R_S` under `φ : R_S ≃+* T_S`. -/
theorem annihilator_pullback_duality (φ : R_S ≃+* T_S) {H : HeckeOrthogonalRing T_S A B}
    (hV : ValidHeckeSplit H) (hcusp : (cuspCongruenceIdeal H).annihilator = ⊥)
    (hendo : (endoCongruenceIdeal H).annihilator = ⊥) :
    (cuspKernelIdeal (pullbackDeformationRing φ H)).annihilator =
        endoKernelIdeal (pullbackDeformationRing φ H) ∧
      (endoKernelIdeal (pullbackDeformationRing φ H)).annihilator =
        cuspKernelIdeal (pullbackDeformationRing φ H) := by
  have hVP := validHeckeSplit_pullback φ hV
  exact ⟨(annihilator_cuspKernel_eq_iff hVP).mpr (by rwa [endoCongruenceIdeal_pullback_eq]),
    (annihilator_endoKernel_eq_iff hVP).mpr (by rwa [cuspCongruenceIdeal_pullback_eq])⟩

end DeformationInvariance

/-! ### 3. GSp(4) Spinor vs Standard Euler Polynomials & Yoshida / Klingen Factorizations -/

/-- Symplectic Yoshida Satake parameters recording two GL(2) traces with common similitude. -/
structure YoshidaSpinorAlgebra (R : Type*) [CommRing R] where
  /-- Unramified Hecke trace `a_ℓ(f_1)` of the first GL(2) component. -/
  traceFirst : R
  /-- Unramified Hecke trace `a_ℓ(f_2)` of the second GL(2) component. -/
  traceSecond : R
  /-- Shared symplectic similitude eigenvalue `ν = α_1 β_1 = α_2 β_2`. -/
  similitude : R

section SatakePolynomials

variable {R : Type*} [CommRing R]

/-- Unramified GL(2) monic Hecke polynomial `X^2 - tr * X + sim`. -/
noncomputable def gl2HeckePoly (tr sim : R) : Polynomial R := X ^ 2 - C tr * X + C sim
/-- Unramified GL(2) reciprocal Euler polynomial `1 - tr * X + sim * X^2`. -/
noncomputable def gl2EulerPoly (tr sim : R) : Polynomial R := 1 - C tr * X + C sim * X ^ 2
/-- Unramified GSp(4) monic degree-4 spinor Hecke polynomial. -/
noncomputable def spinorHeckePoly (a b nu : R) : Polynomial R :=
  X ^ 4 - C a * X ^ 3 + C b * X ^ 2 - C (nu * a) * X + C (nu ^ 2)
/-- Unramified GSp(4) reciprocal degree-4 spinor Euler polynomial. -/
noncomputable def spinorEulerPoly (a b nu : R) : Polynomial R :=
  1 - C a * X + C b * X ^ 2 - C (nu * a) * X ^ 3 + C (nu ^ 2) * X ^ 4
/-- Unramified GSp(4) monic degree-5 standard Hecke polynomial homogenized by similitude `nu`. -/
noncomputable def standardHeckePoly (a b nu : R) : Polynomial R :=
  (X - C nu) * (X ^ 4 - C (b - 2 * nu) * X ^ 3 + C (nu * (a ^ 2 - 2 * b + 2 * nu)) * X ^ 2 -
    C (nu ^ 2 * (b - 2 * nu)) * X + C (nu ^ 4))
/-- Evaluation of `gl2HeckePoly tr sim` at `x : R`. -/
@[scoped simp] theorem eval_gl2HeckePoly (tr sim x : R) :
    (gl2HeckePoly tr sim).eval x = x ^ 2 - tr * x + sim := by simp [gl2HeckePoly]
/-- Evaluation of `gl2EulerPoly tr sim` at `x : R`. -/
@[scoped simp] theorem eval_gl2EulerPoly (tr sim x : R) :
    (gl2EulerPoly tr sim).eval x = 1 - tr * x + sim * x ^ 2 := by simp [gl2EulerPoly]
/-- Evaluation of `spinorHeckePoly a b nu` at `x : R`. -/
@[scoped simp] theorem eval_spinorHeckePoly (a b nu x : R) :
    (spinorHeckePoly a b nu).eval x =
      x ^ 4 - a * x ^ 3 + b * x ^ 2 - nu * a * x + nu ^ 2 := by simp [spinorHeckePoly]
/-- Evaluation of `spinorEulerPoly a b nu` at `x : R`. -/
@[scoped simp] theorem eval_spinorEulerPoly (a b nu x : R) :
    (spinorEulerPoly a b nu).eval x =
      1 - a * x + b * x ^ 2 - nu * a * x ^ 3 + nu ^ 2 * x ^ 4 := by simp [spinorEulerPoly]
/-- Evaluation of `standardHeckePoly a b nu` at `x : R`. -/
theorem eval_standardHeckePoly (a b nu x : R) :
    (standardHeckePoly a b nu).eval x =
      (x - nu) * (x ^ 4 - (b - 2 * nu) * x ^ 3 + nu * (a ^ 2 - 2 * b + 2 * nu) * x ^ 2 -
        nu ^ 2 * (b - 2 * nu) * x + nu ^ 4) := by simp [standardHeckePoly]
/-- Over `[Nontrivial R]`, `gl2HeckePoly tr sim` has polynomial degree `2`. -/
theorem degree_gl2HeckePoly [Nontrivial R] (tr sim : R) : (gl2HeckePoly tr sim).degree = 2 := by
  rw [gl2HeckePoly]
  compute_degree!
/-- Over `[Nontrivial R]`, `spinorHeckePoly a b nu` has degree `4` and is monic. -/
theorem degree_spinorHeckePoly [Nontrivial R] (a b nu : R) :
    (spinorHeckePoly a b nu).degree = 4 ∧ (spinorHeckePoly a b nu).Monic := by
  rw [spinorHeckePoly]
  exact ⟨by compute_degree!, by monicity!⟩
/-- Over `[Nontrivial R]`, `standardHeckePoly a b nu` has polynomial degree `5`. -/
theorem degree_standardHeckePoly [Nontrivial R] (a b nu : R) :
    (standardHeckePoly a b nu).degree = 5 := by
  have hexp : standardHeckePoly a b nu =
      X ^ 5 - C (b - nu) * X ^ 4 + C (nu * (a ^ 2 - b)) * X ^ 3 -
        C (nu ^ 2 * (a ^ 2 - b)) * X ^ 2 + C (nu ^ 3 * (b - nu)) * X - C (nu ^ 5) := by
    rw [standardHeckePoly]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hexp]
  compute_degree!
/-- Root factorization `gl2HeckePoly (α + β) (α * β) = (X - C α) * (X - C β)`. -/
theorem gl2HeckePoly_satake_roots (α β : R) :
    gl2HeckePoly (α + β) (α * β) = (X - C α) * (X - C β) := by
  rw [gl2HeckePoly]
  simp only [map_add, map_mul]
  ring
/-- Extensionality for `YoshidaSpinorAlgebra`. -/
theorem yoshidaSpinorAlgebra_ext {Y₁ Y₂ : YoshidaSpinorAlgebra R}
    (h₁ : Y₁.traceFirst = Y₂.traceFirst) (h₂ : Y₁.traceSecond = Y₂.traceSecond)
    (h₃ : Y₁.similitude = Y₂.similitude) : Y₁ = Y₂ := by
  cases Y₁
  cases Y₂
  congr
/-- Spinor trace `a_ℓ(f_1) + a_ℓ(f_2)` of a Yoshida endoscopic lift. -/
def yoshidaTraceSum (Y : YoshidaSpinorAlgebra R) : R := Y.traceFirst + Y.traceSecond
/-- Degree-2 spinor middle coefficient `2 ν + a_ℓ(f_1) a_ℓ(f_2)` of a Yoshida lift. -/
def yoshidaMidCoeff (Y : YoshidaSpinorAlgebra R) : R :=
  2 * Y.similitude + Y.traceFirst * Y.traceSecond
/-- **Yoshida Endoscopic Spinor Factorization (Monic Form)**. -/
theorem yoshida_spinorHeckePoly_factor (Y : YoshidaSpinorAlgebra R) :
    spinorHeckePoly (yoshidaTraceSum Y) (yoshidaMidCoeff Y) Y.similitude =
      gl2HeckePoly Y.traceFirst Y.similitude * gl2HeckePoly Y.traceSecond Y.similitude := by
  rw [spinorHeckePoly, gl2HeckePoly, gl2HeckePoly, yoshidaTraceSum, yoshidaMidCoeff]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring
/-- **Yoshida Endoscopic Spinor Factorization (Euler Factor Form)**. -/
theorem yoshida_spinorEulerPoly_factor (Y : YoshidaSpinorAlgebra R) :
    spinorEulerPoly (yoshidaTraceSum Y) (yoshidaMidCoeff Y) Y.similitude =
      gl2EulerPoly Y.traceFirst Y.similitude * gl2EulerPoly Y.traceSecond Y.similitude := by
  rw [spinorEulerPoly, gl2EulerPoly, gl2EulerPoly, yoshidaTraceSum, yoshidaMidCoeff]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring
/-- Degree-4 Rankin-Selberg polynomial `(X - α₁ α₂)(X - α₁ β₂)(X - β₁ α₂)(X - β₁ β₂)`. -/
noncomputable def rankinSelbergPoly (α₁ β₁ α₂ β₂ : R) : Polynomial R :=
  (X - C (α₁ * α₂)) * (X - C (α₁ * β₂)) * (X - C (β₁ * α₂)) * (X - C (β₁ * β₂))
/-- **Yoshida Degree-5 Standard / Rankin-Selberg Factorization** for `α₁ β₁ = α₂ β₂ = ν`. -/
theorem yoshida_standardPoly_factor {α₁ β₁ α₂ β₂ ν : R} (h₁ : α₁ * β₁ = ν) (h₂ : α₂ * β₂ = ν) :
    standardHeckePoly ((α₁ + β₁) + (α₂ + β₂)) (2 * ν + (α₁ + β₁) * (α₂ + β₂)) ν =
      (X - C ν) * rankinSelbergPoly α₁ β₁ α₂ β₂ := by
  subst h₁
  rw [standardHeckePoly, rankinSelbergPoly]
  have hc₂ : (α₁ * β₁) * (((α₁ + β₁) + (α₂ + β₂)) ^ 2 -
      2 * (2 * (α₁ * β₁) + (α₁ + β₁) * (α₂ + β₂)) + 2 * (α₁ * β₁)) =
      (α₁ * β₁) * (α₂ ^ 2 + β₂ ^ 2) + (α₂ * β₂) * (α₁ ^ 2 + β₁ ^ 2) +
        2 * (α₁ * β₁) * (α₂ * β₂) := by
    have hr : (α₁ * β₁) * (((α₁ + β₁) + (α₂ + β₂)) ^ 2 -
        2 * (2 * (α₁ * β₁) + (α₁ + β₁) * (α₂ + β₂)) + 2 * (α₁ * β₁)) =
        (α₁ * β₁) * (α₂ ^ 2 + β₂ ^ 2) + (α₁ * β₁) * (α₁ ^ 2 + β₁ ^ 2) +
          2 * (α₁ * β₁) * (α₂ * β₂) := by ring
    rw [hr]
    nth_rw 2 [← h₂]
  have hc₃ : (α₁ * β₁) ^ 2 * (2 * (α₁ * β₁) + (α₁ + β₁) * (α₂ + β₂) - 2 * (α₁ * β₁)) =
      (α₁ * β₁) * (α₂ * β₂) * ((α₁ + β₁) * (α₂ + β₂)) := by
    simp only [h₂]
    ring
  have hc₄ : (α₁ * β₁) ^ 4 = (α₁ * β₁) ^ 2 * (α₂ * β₂) ^ 2 := by
    simp only [h₂]
    ring
  rw [hc₂, hc₃, hc₄]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
  ring
/-- Saito-Kurokawa specialization pairing `af` (similitude `qv`) with `(qv, 1)`. -/
def saitoKurokawaAlgebra (af qv : R) : YoshidaSpinorAlgebra R := ⟨af, qv + 1, qv⟩
/-- **Saito-Kurokawa Spinor Factorization (Monic Root Form)**: `(X - q_v)(X - 1) P_f(X)`. -/
theorem saitoKurokawa_spinor_factor (af qv : R) :
    spinorHeckePoly (yoshidaTraceSum (saitoKurokawaAlgebra af qv))
        (yoshidaMidCoeff (saitoKurokawaAlgebra af qv)) qv =
      (X - C qv) * (X - 1) * gl2HeckePoly af qv := by
  have hY := yoshida_spinorHeckePoly_factor (saitoKurokawaAlgebra af qv)
  have heis : gl2HeckePoly (qv + 1) qv = (X - C qv) * (X - 1) := by
    have h1 := gl2HeckePoly_satake_roots qv 1
    rwa [mul_one, map_one] at h1
  change spinorHeckePoly _ _ (saitoKurokawaAlgebra af qv).similitude = _
  rw [hY, saitoKurokawaAlgebra, heis, mul_comm]
/-- **Saito-Kurokawa Spinor Factorization (Euler Factor Form)**: `(1 - q_v X)(1 - X) P_f(X)`. -/
theorem saitoKurokawa_euler_factor (af qv : R) :
    spinorEulerPoly (yoshidaTraceSum (saitoKurokawaAlgebra af qv))
        (yoshidaMidCoeff (saitoKurokawaAlgebra af qv)) qv =
      (1 - C qv * X) * (1 - X) * gl2EulerPoly af qv := by
  have hY := yoshida_spinorEulerPoly_factor (saitoKurokawaAlgebra af qv)
  have heis : gl2EulerPoly (qv + 1) qv = (1 - C qv * X) * (1 - X) := by
    rw [gl2EulerPoly]
    simp only [map_add, map_one]
    ring
  change spinorEulerPoly _ _ (saitoKurokawaAlgebra af qv).similitude = _
  rw [hY, saitoKurokawaAlgebra, heis, mul_comm]
/-- Weight-`k` arithmetic Klingen-Eisenstein trace `a_ℓ(f) + ℓ^(k - 1) + ℓ^(k - 2)` (`2 ≤ k`). -/
def klingenWeightTrace (af ell : R) (k : ℕ) (hk : 2 ≤ k) : R :=
  let kSub : {n : ℕ // n + 2 = k} := ⟨k - 2, Nat.sub_add_cancel hk⟩
  af + ell ^ (kSub.1 + 1) + ell ^ kSub.1
/-- Weight-`k` arithmetic Saito-Kurokawa Satake parameter algebra (`2 ≤ k`). -/
def klingenWeightAlgebra (af ell : R) (k : ℕ) (hk : 2 ≤ k) : YoshidaSpinorAlgebra R :=
  let kSub : {n : ℕ // n + 2 = k} := ⟨k - 2, Nat.sub_add_cancel hk⟩
  ⟨af, ell ^ (kSub.1 + 1) + ell ^ kSub.1, ell ^ (2 * kSub.1 + 1)⟩
/-- **Weight-`k` Klingen-Eisenstein / Saito-Kurokawa Spinor Factorization** (`2 ≤ k`). -/
theorem klingenWeight_spinor_factor (af ell : R) {k : ℕ} (hk : 2 ≤ k) :
    spinorHeckePoly (klingenWeightTrace af ell k hk)
        (yoshidaMidCoeff (klingenWeightAlgebra af ell k hk)) (ell ^ (2 * k - 3)) =
      (X - C (ell ^ (k - 1))) * (X - C (ell ^ (k - 2))) *
        gl2HeckePoly af (ell ^ (2 * k - 3)) := by
  have hk1 : k - 2 + 1 = k - 1 := by omega
  have hk2 : 2 * (k - 2) + 1 = 2 * k - 3 := by omega
  have hpow : ell ^ (k - 1) * ell ^ (k - 2) = ell ^ (2 * k - 3) := by
    rw [← pow_add, show (k - 1) + (k - 2) = 2 * k - 3 by omega]
  have htr : yoshidaTraceSum (klingenWeightAlgebra af ell k hk) = klingenWeightTrace af ell k hk :=
    by simp only [yoshidaTraceSum, klingenWeightAlgebra, klingenWeightTrace, add_assoc]
  have hsim : (klingenWeightAlgebra af ell k hk).similitude = ell ^ (2 * k - 3) := by
    simp only [klingenWeightAlgebra, hk2]
  have hY := yoshida_spinorHeckePoly_factor (klingenWeightAlgebra af ell k hk)
  rw [htr, hsim] at hY
  have hsec : (klingenWeightAlgebra af ell k hk).traceSecond = ell ^ (k - 1) + ell ^ (k - 2) := by
    simp only [klingenWeightAlgebra, hk1]
  have hfir : (klingenWeightAlgebra af ell k hk).traceFirst = af := rfl
  rw [hY, hfir, hsec, ← hpow, gl2HeckePoly_satake_roots (ell ^ (k - 1)) (ell ^ (k - 2))]
  ring

end SatakePolynomials

section EndoscopicCongruence

variable {R T A B : Type*} [CommRing R] [CommRing T] [CommRing A] [CommRing B]

/-- **Yoshida Eigenvalue Congruence into `η_Π`**: `a_ℓ(Π) - (a_ℓ(f_1) + a_ℓ(f_2)) ∈ η_Π`. -/
theorem yoshida_trace_sub_mem_congruence (H : HeckeOrthogonalRing T A B) (ι : R →+* T)
    (Y : YoshidaSpinorAlgebra R) (t_ell : T)
    (hendo : H.endoProj t_ell = H.endoProj (ι (yoshidaTraceSum Y))) :
    H.cuspProj t_ell - (H.cuspProj (ι Y.traceFirst) + H.cuspProj (ι Y.traceSecond)) ∈
      cuspCongruenceIdeal H := by
  have hker : t_ell - ι (yoshidaTraceSum Y) ∈ endoKernelIdeal H := by
    rw [mem_endoKernelIdeal_iff, map_sub, hendo, sub_self]
  have hmap := Ideal.mem_map_of_mem H.cuspProj hker
  rwa [yoshidaTraceSum, map_add, map_sub, map_add] at hmap
/-- **Yoshida Rankin-Selberg Congruence & Mod-`η_Π` Spinor Factorization**. -/
theorem yoshida_rankin_and_mod_factor (H : HeckeOrthogonalRing T A B) (ι : R →+* T)
    (Y : YoshidaSpinorAlgebra R) (t_ell u_ell : T)
    (ht : H.endoProj t_ell = H.endoProj (ι (yoshidaTraceSum Y)))
    (hu : H.endoProj u_ell = H.endoProj (ι (yoshidaMidCoeff Y))) :
    (H.cuspProj u_ell - 2 * H.cuspProj (ι Y.similitude)) -
        H.cuspProj (ι Y.traceFirst) * H.cuspProj (ι Y.traceSecond) ∈ cuspCongruenceIdeal H ∧
      Polynomial.map (Ideal.Quotient.mk (cuspCongruenceIdeal H))
          (spinorHeckePoly (H.cuspProj t_ell) (H.cuspProj u_ell) (H.cuspProj (ι Y.similitude))) =
        Polynomial.map (Ideal.Quotient.mk (cuspCongruenceIdeal H))
          (gl2HeckePoly (H.cuspProj (ι Y.traceFirst)) (H.cuspProj (ι Y.similitude)) *
            gl2HeckePoly (H.cuspProj (ι Y.traceSecond)) (H.cuspProj (ι Y.similitude))) := by
  have hu_ker : u_ell - ι (yoshidaMidCoeff Y) ∈ endoKernelIdeal H := by
    rw [mem_endoKernelIdeal_iff, map_sub, hu, sub_self]
  have hu_mem := Ideal.mem_map_of_mem H.cuspProj hu_ker
  have hu_exp : H.cuspProj (u_ell - ι (yoshidaMidCoeff Y)) =
      H.cuspProj u_ell - (2 * H.cuspProj (ι Y.similitude) +
        H.cuspProj (ι Y.traceFirst) * H.cuspProj (ι Y.traceSecond)) := by
    simp only [yoshidaMidCoeff, map_sub, map_add, map_mul, map_ofNat]
  have hrankin : (H.cuspProj u_ell - 2 * H.cuspProj (ι Y.similitude)) -
      H.cuspProj (ι Y.traceFirst) * H.cuspProj (ι Y.traceSecond) =
        H.cuspProj (u_ell - ι (yoshidaMidCoeff Y)) := by
    rw [hu_exp]
    ring
  refine ⟨hrankin ▸ hu_mem, ?_⟩
  let q := Ideal.Quotient.mk (cuspCongruenceIdeal H)
  have hq_t : q (H.cuspProj t_ell) = q (H.cuspProj (ι Y.traceFirst) + H.cuspProj (ι Y.traceSecond))
    := Ideal.Quotient.eq.mpr (yoshida_trace_sub_mem_congruence H ι Y t_ell ht)
  have hq_u : q (H.cuspProj u_ell) = q (2 * H.cuspProj (ι Y.similitude) +
      H.cuspProj (ι Y.traceFirst) * H.cuspProj (ι Y.traceSecond)) := by
    rw [Ideal.Quotient.eq, ← hu_exp]
    exact hu_mem
  let YA : YoshidaSpinorAlgebra A :=
    ⟨H.cuspProj (ι Y.traceFirst), H.cuspProj (ι Y.traceSecond), H.cuspProj (ι Y.similitude)⟩
  rw [← yoshida_spinorHeckePoly_factor YA]
  simp only [spinorHeckePoly, yoshidaTraceSum, yoshidaMidCoeff, YA, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    map_mul, map_pow]
  rw [hq_t, hq_u]
/-- **Klingen-Eisenstein / Saito-Kurokawa Unramified Congruence Law** across unramified primes. -/
theorem klingen_unramified_congruence {ιIdx : Type*} (H : HeckeOrthogonalRing T A B)
    (hV : ValidHeckeSplit H) (ι : R →+* T) {k : ℕ} (hk : 2 ≤ k) (af ell : ιIdx → R)
    (t : ιIdx → T) (hendo : ∀ i : ιIdx,
      H.endoProj (t i) = H.endoProj (ι (klingenWeightTrace (af i) (ell i) k hk))) :
    (∀ i : ιIdx, H.cuspProj (t i) - (H.cuspProj (ι (af i)) + H.cuspProj (ι (ell i)) ^ (k - 1) +
        H.cuspProj (ι (ell i)) ^ (k - 2)) ∈ cuspCongruenceIdeal H) ∧
      (∀ i : ιIdx, hidaCongruenceTriadEquiv H hV
          (Ideal.Quotient.mk (cuspCongruenceIdeal H) (H.cuspProj (t i))) =
        Ideal.Quotient.mk (endoCongruenceIdeal H)
          (H.endoProj (ι (klingenWeightTrace (af i) (ell i) k hk)))) := by
  have hk1 : k - 2 + 1 = k - 1 := by omega
  refine ⟨fun i => ?_, fun i => by rw [hidaCongruenceTriadEquiv_mk, hendo i]⟩
  have hdiff :=
    yoshida_trace_sub_mem_congruence H ι (klingenWeightAlgebra (af i) (ell i) k hk) (t i) (by
      simp only [yoshidaTraceSum, klingenWeightAlgebra, ← add_assoc]
      exact hendo i)
  simpa only [klingenWeightAlgebra, hk1, map_add, map_pow, ← add_assoc] using hdiff

end EndoscopicCongruence

/-! ### 4. Valuation & Algebraic L-Value Divisibility Law (Urban Thm. B / Brown Thm. 1.2) -/

section ValuationDivisibility

/-- Arithmetic Klingen congruence ideal over `ℤ` with prime `primeMod`, `algLVal`, and generator. -/
structure KlingenValuationIdeal where
  /-- Rational prime `p` at which `p`-adic congruence divisibility is measured. -/
  primeMod : ℕ
  /-- Normalized algebraic `L`-value `L_alg ∈ ℤ` controlling endoscopic congruences. -/
  algLVal : ℤ
  /-- Integer generator `g_η ∈ ℤ` of the cuspidal congruence ideal `η_Π = Ideal.span {g_η}`. -/
  congruenceGen : ℤ
/-- Extensionality for `KlingenValuationIdeal`. -/
theorem klingenValuationIdeal_ext {K₁ K₂ : KlingenValuationIdeal}
    (h₁ : K₁.primeMod = K₂.primeMod) (h₂ : K₁.algLVal = K₂.algLVal)
    (h₃ : K₁.congruenceGen = K₂.congruenceGen) : K₁ = K₂ := by
  cases K₁
  cases K₂
  congr
/-- Validity predicate: `primeMod` is prime, `algLVal ≠ 0`, `congruenceGen ≠ 0`, and `L ∣ g`. -/
def ValidKlingenValuation (K : KlingenValuationIdeal) : Prop :=
  Nat.Prime K.primeMod ∧ K.algLVal ≠ 0 ∧ K.congruenceGen ≠ 0 ∧ K.algLVal ∣ K.congruenceGen
/-- Guarded `p`-adic valuation `v_p(|L_alg|)` of the normalized algebraic `L`-value of `K`. -/
def algLPadicVal (K : KlingenValuationIdeal) [hp : Fact (Nat.Prime K.primeMod)]
    (hL : K.algLVal ≠ 0) : ℕ :=
  padicValNat (⟨K.primeMod, hp.out.two_le⟩ : {p : ℕ // 2 ≤ p}).1
    (⟨K.algLVal.natAbs, Int.natAbs_pos.mpr hL⟩ : {n : ℕ // 0 < n}).1
/-- Unfolding identity `algLPadicVal K hL = padicValNat K.primeMod K.algLVal.natAbs`. -/
@[scoped simp] theorem algLPadicVal_eq_padicValNat (K : KlingenValuationIdeal)
    [Fact (Nat.Prime K.primeMod)] (hL : K.algLVal ≠ 0) :
    algLPadicVal K hL = padicValNat K.primeMod K.algLVal.natAbs := rfl
/-- Guarded `padicValNat` divisibility: `m ≤ padicValNat p z.natAbs` gives `p^m ∣ z.natAbs`. -/
theorem pow_dvd_natAbs_of_le_padicVal {p : ℕ} [hp : Fact (Nat.Prime p)] {z : ℤ} (hz : z ≠ 0)
    {m : ℕ} (hm : m ≤ padicValNat p z.natAbs) : p ^ m ∣ z.natAbs := by
  rw [Nat.padicValNat_def] at hm
  exact (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one (Int.natAbs_ne_zero.mpr hz)).mpr hm
/-- Integer power divisibility `(p : ℤ) ^ m ∣ K.algLVal` whenever `m ≤ algLPadicVal K hL`. -/
theorem int_pow_dvd_algLVal (K : KlingenValuationIdeal) [Fact (Nat.Prime K.primeMod)]
    (hL : K.algLVal ≠ 0) {m : ℕ} (hm : m ≤ algLPadicVal K hL) :
    (K.primeMod : ℤ) ^ m ∣ K.algLVal := by
  rw [algLPadicVal_eq_padicValNat] at hm
  have hint : ((K.primeMod ^ m : ℕ) : ℤ) ∣ (K.algLVal.natAbs : ℤ) :=
    Int.ofNat_dvd.mpr (pow_dvd_natAbs_of_le_padicVal hL hm)
  rw [Nat.cast_pow] at hint
  exact dvd_trans hint Int.natAbs_dvd_self
/-- Fiber congruence algebra `ℤ ×_C ℤ` modulo `Ideal.span {K.congruenceGen}`. -/
def klingenSpanFiber (K : KlingenValuationIdeal) :
    FiberCongruenceAlgebra ℤ ℤ (ℤ ⧸ Ideal.span {K.congruenceGen}) :=
  ⟨Ideal.Quotient.mk (Ideal.span {K.congruenceGen}),
    Ideal.Quotient.mk (Ideal.span {K.congruenceGen})⟩
/-- Orthogonal Hecke splitting attached to `K : KlingenValuationIdeal`. -/
def klingenHeckeRing (K : KlingenValuationIdeal) :
    HeckeOrthogonalRing (fiberHeckeSubring (klingenSpanFiber K)) ℤ ℤ :=
  fiberOrthogonalRing (klingenSpanFiber K)
/-- `klingenSpanFiber K` satisfies `ValidFiberCongruence`. -/
theorem validFiberCongruence_klingen (K : KlingenValuationIdeal) :
    ValidFiberCongruence (klingenSpanFiber K) :=
  ⟨Ideal.Quotient.mk_surjective, Ideal.Quotient.mk_surjective⟩
/-- `klingenHeckeRing K` satisfies `ValidHeckeSplit`. -/
theorem validHeckeSplit_klingen (K : KlingenValuationIdeal) :
    ValidHeckeSplit (klingenHeckeRing K) := validHeckeSplit_fiber (validFiberCongruence_klingen K)
/-- Cuspidal congruence ideal of `klingenHeckeRing K` equals `Ideal.span {K.congruenceGen}`. -/
theorem cuspCongruenceIdeal_klingen (K : KlingenValuationIdeal) :
    cuspCongruenceIdeal (klingenHeckeRing K) = Ideal.span {K.congruenceGen} := by
  rw [klingenHeckeRing, cuspCongruenceIdeal_fiber_eq_ker]
  exact Ideal.mk_ker
/-- Endoscopic congruence ideal of `klingenHeckeRing K` equals `Ideal.span {K.congruenceGen}`. -/
theorem endoCongruenceIdeal_klingen (K : KlingenValuationIdeal) :
    endoCongruenceIdeal (klingenHeckeRing K) = Ideal.span {K.congruenceGen} := by
  rw [klingenHeckeRing, endoCongruenceIdeal_fiber_eq_ker]
  exact Ideal.mk_ker
/-- Canonical ring isomorphism from `C_0(klingenHeckeRing K)` to `ZMod K.congruenceGen.natAbs`. -/
noncomputable def klingenCohomZModEquiv (K : KlingenValuationIdeal)
    (hg : 2 ≤ K.congruenceGen.natAbs) :
    (fiberHeckeSubring (klingenSpanFiber K) ⧸ cohomCongruenceIdeal (klingenHeckeRing K)) ≃+*
      ZMod K.congruenceGen.natAbs :=
  have hspan : Ideal.span {K.congruenceGen} = Ideal.span {(K.congruenceGen.natAbs : ℤ)} :=
    Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs K.congruenceGen)
  (fiberCohomEquivGlue (klingenSpanFiber K) (validFiberCongruence_klingen K)).trans
    ((Ideal.quotEquivOfEq hspan).trans
      (Int.quotientSpanNatEquivZMod (⟨K.congruenceGen.natAbs, hg⟩ : {n : ℕ // 2 ≤ n}).1))
/-- Inverse of `klingenCohomZModEquiv K hg` lifts `(z : ZMod |g|)` to `(z, z)`. -/
theorem klingenCohomZModEquiv_symm_cast (K : KlingenValuationIdeal)
    (hg : 2 ≤ K.congruenceGen.natAbs) (z : ℤ) :
    (klingenCohomZModEquiv K hg).symm (z : ZMod K.congruenceGen.natAbs) =
      Ideal.Quotient.mk (cohomCongruenceIdeal (klingenHeckeRing K)) ⟨(z, z), rfl⟩ := by
  apply (klingenCohomZModEquiv K hg).injective
  rw [RingEquiv.apply_symm_apply]
  rfl
/-- Positive `p`-adic valuation `1 ≤ algLPadicVal K hV.2.1` implies `2 ≤ K.congruenceGen.natAbs`. -/
theorem two_le_congruenceGen_of_pos_val {K : KlingenValuationIdeal}
    [hp : Fact (Nat.Prime K.primeMod)] (hV : ValidKlingenValuation K)
    (hpos : 1 ≤ algLPadicVal K hV.2.1) : 2 ≤ K.congruenceGen.natAbs := by
  have hdvd_L : K.primeMod ^ 1 ∣ K.algLVal.natAbs :=
    pow_dvd_natAbs_of_le_padicVal hV.2.1 (by rwa [← algLPadicVal_eq_padicValNat])
  rw [pow_one] at hdvd_L
  have hp_dvd := dvd_trans hdvd_L (Int.natAbs_dvd_natAbs.mpr hV.2.2.2)
  exact le_trans hp.out.two_le (Nat.le_of_dvd (Int.natAbs_pos.mpr hV.2.2.1) hp_dvd)
/-- **Urban Theorem B / Brown Theorem 1.2 Valuation Divisibility Law**: `p ^ m ∣ |C_0(T, λ_Π)|`. -/
theorem urban_brown_card_divisibility {K : KlingenValuationIdeal}
    [Fact (Nat.Prime K.primeMod)] (hV : ValidKlingenValuation K)
    [Finite (fiberHeckeSubring (klingenSpanFiber K) ⧸ cohomCongruenceIdeal (klingenHeckeRing K))]
    {m : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ algLPadicVal K hV.2.1) :
    0 < Nat.card (fiberHeckeSubring (klingenSpanFiber K) ⧸
      cohomCongruenceIdeal (klingenHeckeRing K)) ∧
    K.primeMod ^ m ∣
      Nat.card (fiberHeckeSubring (klingenSpanFiber K) ⧸
        cohomCongruenceIdeal (klingenHeckeRing K)) := by
  refine ⟨Nat.card_pos, ?_⟩
  have hg := two_le_congruenceGen_of_pos_val hV (le_trans hm_pos hm_le)
  have hne : NeZero K.congruenceGen.natAbs := ⟨by omega⟩
  rw [Nat.card_congr (klingenCohomZModEquiv K hg).toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  exact dvd_trans (pow_dvd_natAbs_of_le_padicVal hV.2.1 (by rwa [← algLPadicVal_eq_padicValNat]))
    (Int.natAbs_dvd_natAbs.mpr hV.2.2.2)
/-- Mod-`p^m` congruence homomorphism from `C_0(T, λ_Π)` onto `ZMod (K.primeMod ^ m)`. -/
noncomputable def klingenModPowQuotHom {K : KlingenValuationIdeal}
    [Fact (Nat.Prime K.primeMod)] (hV : ValidKlingenValuation K)
    {m : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ algLPadicVal K hV.2.1) :
    (fiberHeckeSubring (klingenSpanFiber K) ⧸ cohomCongruenceIdeal (klingenHeckeRing K)) →+*
      ZMod (K.primeMod ^ m) :=
  have hg := two_le_congruenceGen_of_pos_val hV (le_trans hm_pos hm_le)
  have hdvd : K.primeMod ^ m ∣ K.congruenceGen.natAbs :=
    dvd_trans (pow_dvd_natAbs_of_le_padicVal hV.2.1 (by rwa [← algLPadicVal_eq_padicValNat]))
      (Int.natAbs_dvd_natAbs.mpr hV.2.2.2)
  (ZMod.castHom hdvd (ZMod (K.primeMod ^ m))).comp (klingenCohomZModEquiv K hg).toRingHom
/-- Surjectivity onto `ZMod (p ^ m)` and nonvanishing (`Nontrivial`) of `C_0(T, λ_Π)`. -/
theorem urban_brown_cohom_nontrivial {K : KlingenValuationIdeal}
    [hp : Fact (Nat.Prime K.primeMod)] (hV : ValidKlingenValuation K)
    {m : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ algLPadicVal K hV.2.1) :
    Function.Surjective (klingenModPowQuotHom hV hm_pos hm_le) ∧
      Nontrivial
        (fiberHeckeSubring (klingenSpanFiber K) ⧸ cohomCongruenceIdeal (klingenHeckeRing K)) := by
  have hg := two_le_congruenceGen_of_pos_val hV (le_trans hm_pos hm_le)
  have hdvd : K.primeMod ^ m ∣ K.congruenceGen.natAbs :=
    dvd_trans (pow_dvd_natAbs_of_le_padicVal hV.2.1 (by rwa [← algLPadicVal_eq_padicValNat]))
      (Int.natAbs_dvd_natAbs.mpr hV.2.2.2)
  have hsurj : Function.Surjective (klingenModPowQuotHom hV hm_pos hm_le) :=
    (ZMod.castHom_surjective hdvd).comp (klingenCohomZModEquiv K hg).surjective
  have hfact : Fact (1 < K.primeMod ^ m) :=
    ⟨Nat.one_lt_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm_pos)) hp.out.one_lt⟩
  exact ⟨hsurj, hsurj.nontrivial⟩
/-- **Zero `p`-Adic Valuation Characterization** in `ZMod (p ^ r)` (`1 ≤ r`, `L ≠ 0`). -/
theorem padicValNat_eq_zero_iff_isUnit_zmod {p r : ℕ} [hp : Fact (Nat.Prime p)] (hr : 1 ≤ r)
    {L : ℤ} (hL : L ≠ 0) :
    (padicValNat p L.natAbs = 0 ↔ IsUnit (L : ZMod (p ^ r))) ∧
      (padicValNat p L.natAbs = 0 ↔ Ideal.span {(L : ZMod (p ^ r))} = ⊤) := by
  have hne : L.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hL
  have hv0 : padicValNat p L.natAbs = 0 ↔ ¬p ∣ L.natAbs := by
    rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
    simp [hp.out.ne_one, hne]
  have hun : IsUnit (L.natAbs : ZMod (p ^ r)) ↔ ¬p ∣ L.natAbs := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)]
    rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
  have hui : IsUnit (L : ZMod (p ^ r)) ↔ IsUnit (L.natAbs : ZMod (p ^ r)) := by
    rcases Int.natAbs_eq L with hpos | hneg
    · conv_lhs => rw [hpos]
      rw [Int.cast_natCast]
    · conv_lhs => rw [hneg]
      rw [Int.cast_neg, Int.cast_natCast, IsUnit.neg_iff]
  have hfirst : padicValNat p L.natAbs = 0 ↔ IsUnit (L : ZMod (p ^ r)) := by
    rw [hv0, ← hun, hui]
  exact ⟨hfirst, hfirst.trans Ideal.span_singleton_eq_top.symm⟩
/-- **`p`-Localized DVR Unit Trivialization**: `v_p(L) = 0` forces `Ideal.span {L} = ⊤` in
`ℤ_(p)`. -/
theorem padicValNat_eq_zero_dvr_span_top {p : ℕ} [hp : Fact (Nat.Prime p)]
    [(Ideal.span {(p : ℤ)}).IsPrime] {L : ℤ} (hL : L ≠ 0)
    (hval : padicValNat p L.natAbs = 0) :
    IsUnit (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) L) ∧
      Ideal.span {algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) L} = ⊤ := by
  have hne : L.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hL
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff] at hval
  have hnd : ¬p ∣ L.natAbs :=
    hval.elim (fun h1 => (hp.out.ne_one h1).elim) (fun h2 => h2.elim (fun h0 => (hne h0).elim) id)
  have hnm : L ∈ (Ideal.span {(p : ℤ)}).primeCompl := by
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]
    exact fun hdvd => hnd (Int.ofNat_dvd_left.mp hdvd)
  have hunit : IsUnit (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) L) :=
    IsLocalization.map_units (Localization.AtPrime (Ideal.span {(p : ℤ)})) ⟨L, hnm⟩
  exact ⟨hunit, Ideal.span_singleton_eq_top.mpr hunit⟩
/-- **General Unit `L`-Value Congruence Trivialization**: `IsUnit L` with `(L) ≤ η_Π` forces
`η_Π = ⊤`, `η_endo = ⊤`, and `cohomCongruenceIdeal H = ⊤`. -/
theorem congruenceIdeal_eq_top_of_isUnit {T A B : Type*} [CommRing T] [CommRing A] [CommRing B]
    {H : HeckeOrthogonalRing T A B} (hV : ValidHeckeSplit H) {L : A} (hU : IsUnit L)
    (hle : Ideal.span {L} ≤ cuspCongruenceIdeal H) :
    cuspCongruenceIdeal H = ⊤ ∧ endoCongruenceIdeal H = ⊤ ∧ cohomCongruenceIdeal H = ⊤ := by
  have hcusp : cuspCongruenceIdeal H = ⊤ := by
    rwa [Ideal.span_singleton_eq_top.mpr hU, top_le_iff] at hle
  have hcohom : cohomCongruenceIdeal H = ⊤ := by
    rw [← comap_cuspCongruenceIdeal_eq hV.1, hcusp, Ideal.comap_top]
  have hendo : endoCongruenceIdeal H = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : T) ∈ Ideal.comap H.endoProj (endoCongruenceIdeal H) := by
      rw [comap_endoCongruenceIdeal_eq hV.2.1, hcohom]
      exact Submodule.mem_top
    rwa [Ideal.mem_comap, map_one] at h1
  exact ⟨hcusp, hendo, hcohom⟩

end ValuationDivisibility

/-! ### 5. Closed Ground Realizations & Hypothesis-Sharpness Obstructions -/

section GroundAndSharpness

/-- Closed fiber-product congruence algebra over `ℤ` at `(p, m) = (5, 2)` (`p^m = 25`). -/
def skMod25Fiber : FiberCongruenceAlgebra ℤ ℤ (ZMod 25) :=
  intModPowFiberAlgebra 5 2 (by decide) (by decide)
/-- Closed orthogonal Hecke splitting at `(p, m) = (5, 2)`. -/
def skMod25Hecke : HeckeOrthogonalRing (fiberHeckeSubring skMod25Fiber) ℤ ℤ :=
  fiberOrthogonalRing skMod25Fiber
/-- Closed ring equivalence identifying the mod-`25` congruence module with `ZMod 25`. -/
noncomputable def skMod25CohomEquiv :
    (fiberHeckeSubring skMod25Fiber ⧸ cohomCongruenceIdeal skMod25Hecke) ≃+* ZMod 25 :=
  intModPowCohomEquiv 5 2 (by decide) (by decide)
/-- Closed ground realization at `(p, m) = (5, 2)` with congruence module cardinality `25`. -/
theorem skMod25_ground_realization :
    ValidFiberCongruence skMod25Fiber ∧ ValidHeckeSplit skMod25Hecke ∧
      Nat.card (fiberHeckeSubring skMod25Fiber ⧸ cohomCongruenceIdeal skMod25Hecke) = 25 := by
  have hVF : ValidFiberCongruence skMod25Fiber :=
    validFiberCongruence_intModPow 5 2 (by decide) (by decide)
  refine ⟨hVF, validHeckeSplit_fiber hVF, ?_⟩
  rw [Nat.card_congr skMod25CohomEquiv.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
/-- Closed evaluation of `skMod25CohomEquiv` on `(29, 4)`. -/
theorem skMod25_cohomEquiv_eval :
    skMod25CohomEquiv (Ideal.Quotient.mk (cohomCongruenceIdeal skMod25Hecke)
      ⟨(29, 4), show skMod25Fiber.cuspAug 29 = skMod25Fiber.endoAug 4 by decide⟩) =
        (4 : ZMod 25) := by
  change ((29 : ℤ) : ZMod 25) = (4 : ZMod 25)
  decide
/-- Closed fiber-product congruence algebra over `ℤ` at `(p, m) = (7, 1)` (`p^m = 7`). -/
def skMod7Fiber : FiberCongruenceAlgebra ℤ ℤ (ZMod 7) :=
  intModPowFiberAlgebra 7 1 (by decide) (by decide)
/-- Closed orthogonal Hecke splitting at `(p, m) = (7, 1)`. -/
def skMod7Hecke : HeckeOrthogonalRing (fiberHeckeSubring skMod7Fiber) ℤ ℤ :=
  fiberOrthogonalRing skMod7Fiber
/-- Closed ring equivalence identifying the mod-`7` congruence module with `ZMod 7`. -/
noncomputable def skMod7CohomEquiv :
    (fiberHeckeSubring skMod7Fiber ⧸ cohomCongruenceIdeal skMod7Hecke) ≃+* ZMod 7 :=
  intModPowCohomEquiv 7 1 (by decide) (by decide)
/-- Closed ground realization at `(p, m) = (7, 1)` with congruence module cardinality `7`. -/
theorem skMod7_ground_realization :
    ValidFiberCongruence skMod7Fiber ∧ ValidHeckeSplit skMod7Hecke ∧
      Nat.card (fiberHeckeSubring skMod7Fiber ⧸ cohomCongruenceIdeal skMod7Hecke) = 7 := by
  have hVF : ValidFiberCongruence skMod7Fiber :=
    validFiberCongruence_intModPow 7 1 (by decide) (by decide)
  refine ⟨hVF, validHeckeSplit_fiber hVF, ?_⟩
  rw [Nat.card_congr skMod7CohomEquiv.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
/-- Closed evaluation of `skMod7CohomEquiv` on `(240, 2)`. -/
theorem skMod7_cohomEquiv_eval :
    skMod7CohomEquiv (Ideal.Quotient.mk (cohomCongruenceIdeal skMod7Hecke)
      ⟨(240, 2), show skMod7Fiber.cuspAug 240 = skMod7Fiber.endoAug 2 by decide⟩) =
        (2 : ZMod 7) := by
  change ((240 : ℤ) : ZMod 7) = (2 : ZMod 7)
  decide
/-- First closed ground inhabitant theorem for `HeckeOrthogonalRing` (`ZMod 25`). -/
theorem exists_heckeOrthogonalRing_mod25 :
    ∃ H : HeckeOrthogonalRing (fiberHeckeSubring skMod25Fiber) ℤ ℤ,
      ValidHeckeSplit H ∧ cuspCongruenceIdeal H = RingHom.ker skMod25Fiber.cuspAug :=
  ⟨skMod25Hecke, skMod25_ground_realization.2.1, cuspCongruenceIdeal_fiber_eq_ker skMod25Fiber⟩
/-- Second closed ground inhabitant theorem for `HeckeOrthogonalRing` (`ZMod 7`). -/
theorem exists_heckeOrthogonalRing_mod7 :
    ∃ H : HeckeOrthogonalRing (fiberHeckeSubring skMod7Fiber) ℤ ℤ,
      ValidHeckeSplit H ∧ cuspCongruenceIdeal H = RingHom.ker skMod7Fiber.cuspAug :=
  ⟨skMod7Hecke, skMod7_ground_realization.2.1, cuspCongruenceIdeal_fiber_eq_ker skMod7Fiber⟩
/-- First closed ground inhabitant theorem for `FiberCongruenceAlgebra` (`ZMod 25`). -/
theorem exists_fiberCongruenceAlgebra_mod25 :
    ∃ F : FiberCongruenceAlgebra ℤ ℤ (ZMod 25),
      ValidFiberCongruence F ∧ ((29, 4) : ℤ × ℤ) ∈ fiberHeckeSubring F :=
  ⟨skMod25Fiber, skMod25_ground_realization.1,
    show skMod25Fiber.cuspAug 29 = skMod25Fiber.endoAug 4 by decide⟩
/-- Second closed ground inhabitant theorem for `FiberCongruenceAlgebra` (`ZMod 7`). -/
theorem exists_fiberCongruenceAlgebra_mod7 :
    ∃ F : FiberCongruenceAlgebra ℤ ℤ (ZMod 7),
      ValidFiberCongruence F ∧ ((240, 2) : ℤ × ℤ) ∈ fiberHeckeSubring F :=
  ⟨skMod7Fiber, skMod7_ground_realization.1,
    show skMod7Fiber.cuspAug 240 = skMod7Fiber.endoAug 2 by decide⟩
/-- Closed Saito-Kurokawa Satake parameters over `ℤ` for Igusa's weight-`10` form at `ℓ = 2`. -/
def igusaChi10At2Spinor : YoshidaSpinorAlgebra ℤ := ⟨-528, 768, 131072⟩
/-- Closed rational Yoshida Satake parameters over `ℚ` for pairs `(2, 1/2)` and `(3/2, 2/3)`. -/
def yoshidaRatUnitSpinor : YoshidaSpinorAlgebra ℚ := ⟨5 / 2, 13 / 6, 1⟩
/-- Closed ground evaluation of Igusa's weight-`10` spinor polynomial at `ℓ = 2`. -/
theorem igusaChi10At2_spinor_eval :
    yoshidaTraceSum igusaChi10At2Spinor = 240 ∧
      yoshidaMidCoeff igusaChi10At2Spinor = -143360 ∧
      (spinorHeckePoly (yoshidaTraceSum igusaChi10At2Spinor)
          (yoshidaMidCoeff igusaChi10At2Spinor) igusaChi10At2Spinor.similitude).eval 256 = 0 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [yoshida_spinorHeckePoly_factor, Polynomial.eval_mul, eval_gl2HeckePoly, eval_gl2HeckePoly]
  norm_num [igusaChi10At2Spinor]
/-- Closed ground evaluation over `ℚ` for `yoshidaRatUnitSpinor` on spinor and standard roots. -/
theorem yoshidaRatUnit_spinor_eval :
    yoshidaTraceSum yoshidaRatUnitSpinor = 14 / 3 ∧
      (spinorHeckePoly (yoshidaTraceSum yoshidaRatUnitSpinor)
          (yoshidaMidCoeff yoshidaRatUnitSpinor) yoshidaRatUnitSpinor.similitude).eval 2 = 0 ∧
      (standardHeckePoly (yoshidaTraceSum yoshidaRatUnitSpinor)
          (yoshidaMidCoeff yoshidaRatUnitSpinor) yoshidaRatUnitSpinor.similitude).eval 3 = 0 := by
  refine ⟨by norm_num [yoshidaTraceSum, yoshidaRatUnitSpinor], ?_, ?_⟩
  · rw [yoshida_spinorHeckePoly_factor, Polynomial.eval_mul, eval_gl2HeckePoly, eval_gl2HeckePoly]
    norm_num [yoshidaRatUnitSpinor]
  · rw [eval_standardHeckePoly]
    norm_num [yoshidaTraceSum, yoshidaMidCoeff, yoshidaRatUnitSpinor]
/-- First closed ground inhabitant theorem for `YoshidaSpinorAlgebra` (over `ℤ`). -/
theorem exists_yoshidaSpinorAlgebra_int :
    ∃ Y : YoshidaSpinorAlgebra ℤ,
      Y.traceFirst = -528 ∧ Y.traceSecond = 768 ∧ Y.similitude = 131072 :=
  ⟨igusaChi10At2Spinor, rfl, rfl, rfl⟩
/-- Second closed ground inhabitant theorem for `YoshidaSpinorAlgebra` (over `ℚ`). -/
theorem exists_yoshidaSpinorAlgebra_rat :
    ∃ Y : YoshidaSpinorAlgebra ℚ,
      Y.traceFirst = 5 / 2 ∧ Y.traceSecond = 13 / 6 ∧ Y.similitude = 1 :=
  ⟨yoshidaRatUnitSpinor, rfl, rfl, rfl⟩
/-- Closed Yoshida valuation ideal at `p = 3` with `v_3(9) = 2` (`ZMod 9` quotient). -/
def yoshidaMod9ValIdeal : KlingenValuationIdeal := ⟨3, 9, 18⟩
/-- Closed Saito-Kurokawa valuation ideal at `p = 7` with `v_7(7) = 1`. -/
def skMod7ValIdeal : KlingenValuationIdeal := ⟨7, 7, 14⟩
/-- Closed coprime unit `L`-value ideal (`L_alg = 1`, `v_5(1) = 0`, `η_Π = ⊤`). -/
def unitTrivialValIdeal : KlingenValuationIdeal := ⟨5, 1, 1⟩
/-- Scoped primality instance for `yoshidaMod9ValIdeal.primeMod = 3`. -/
scoped instance instFactPrimeYoshidaMod9 : Fact (Nat.Prime yoshidaMod9ValIdeal.primeMod) :=
  ⟨by decide⟩
/-- Scoped primality instance for `skMod7ValIdeal.primeMod = 7`. -/
scoped instance instFactPrimeSkMod7 : Fact (Nat.Prime skMod7ValIdeal.primeMod) := ⟨by decide⟩
/-- Scoped primality instance for `unitTrivialValIdeal.primeMod = 5`. -/
scoped instance instFactPrimeUnitVal : Fact (Nat.Prime unitTrivialValIdeal.primeMod) :=
  ⟨by decide⟩
/-- Closed ground verification of `yoshidaMod9ValIdeal` (`p = 3`, `m = 2`, `9 ∣ |C_0| = 18`). -/
theorem yoshidaMod9_valuation_ground :
    ValidKlingenValuation yoshidaMod9ValIdeal ∧
      algLPadicVal yoshidaMod9ValIdeal (by decide) = 2 ∧
      9 ∣ Nat.card (fiberHeckeSubring (klingenSpanFiber yoshidaMod9ValIdeal) ⧸
        cohomCongruenceIdeal (klingenHeckeRing yoshidaMod9ValIdeal)) := by
  have hV : ValidKlingenValuation yoshidaMod9ValIdeal :=
    ⟨by decide, by decide, by decide, ⟨2, by decide⟩⟩
  have hval : algLPadicVal yoshidaMod9ValIdeal (by decide) = 2 := by
    rw [algLPadicVal_eq_padicValNat]
    exact congr_arg Prod.fst
      (Nat.maxPowDvdDiv_of_pow_mul_eq (by decide) (by decide : 3 ^ 2 * 1 = 9) (by decide))
  have hfin : Finite (fiberHeckeSubring (klingenSpanFiber yoshidaMod9ValIdeal) ⧸
      cohomCongruenceIdeal (klingenHeckeRing yoshidaMod9ValIdeal)) :=
    Finite.of_equiv (ZMod 18) (klingenCohomZModEquiv yoshidaMod9ValIdeal (by decide)).symm.toEquiv
  exact ⟨hV, hval, (urban_brown_card_divisibility hV (m := 2) (by decide) (by rw [hval])).2⟩
/-- Closed ground verification of `skMod7ValIdeal` (`p = 7`, `m = 1`, `7 ∣ |C_0| = 14`). -/
theorem skMod7_valuation_ground :
    ValidKlingenValuation skMod7ValIdeal ∧
      algLPadicVal skMod7ValIdeal (by decide) = 1 ∧
      7 ∣ Nat.card (fiberHeckeSubring (klingenSpanFiber skMod7ValIdeal) ⧸
        cohomCongruenceIdeal (klingenHeckeRing skMod7ValIdeal)) := by
  have hV : ValidKlingenValuation skMod7ValIdeal :=
    ⟨by decide, by decide, by decide, ⟨2, by decide⟩⟩
  have hval : algLPadicVal skMod7ValIdeal (by decide) = 1 := by
    rw [algLPadicVal_eq_padicValNat]
    exact congr_arg Prod.fst
      (Nat.maxPowDvdDiv_of_pow_mul_eq (by decide) (by decide : 7 ^ 1 * 1 = 7) (by decide))
  have hfin : Finite (fiberHeckeSubring (klingenSpanFiber skMod7ValIdeal) ⧸
      cohomCongruenceIdeal (klingenHeckeRing skMod7ValIdeal)) :=
    Finite.of_equiv (ZMod 14) (klingenCohomZModEquiv skMod7ValIdeal (by decide)).symm.toEquiv
  exact ⟨hV, hval, (urban_brown_card_divisibility hV (m := 1) (by decide) (by rw [hval])).2⟩
/-- Closed ground verification of `unitTrivialValIdeal` (`v_5(1) = 0`, `η_Π = ⊤`, `|C_0| = 1`). -/
theorem unitTrivial_valuation_ground :
    algLPadicVal unitTrivialValIdeal (by decide) = 0 ∧
      cuspCongruenceIdeal (klingenHeckeRing unitTrivialValIdeal) = ⊤ ∧
      Nat.card (fiberHeckeSubring (klingenSpanFiber unitTrivialValIdeal) ⧸
        cohomCongruenceIdeal (klingenHeckeRing unitTrivialValIdeal)) = 1 := by
  have hval : algLPadicVal unitTrivialValIdeal (by decide) = 0 := by
    rw [algLPadicVal_eq_padicValNat]
    exact congr_arg Prod.fst
      (Nat.maxPowDvdDiv_of_pow_mul_eq (by decide) (by decide : 5 ^ 0 * 1 = 1) (by decide))
  have hspan : cuspCongruenceIdeal (klingenHeckeRing unitTrivialValIdeal) = Ideal.span {(1 : ℤ)} :=
    cuspCongruenceIdeal_klingen unitTrivialValIdeal
  have htop := congruenceIdeal_eq_top_of_isUnit (validHeckeSplit_klingen unitTrivialValIdeal)
    isUnit_one hspan.symm.le
  have hsub : Subsingleton (fiberHeckeSubring (klingenSpanFiber unitTrivialValIdeal) ⧸
      cohomCongruenceIdeal (klingenHeckeRing unitTrivialValIdeal)) :=
    Ideal.Quotient.subsingleton_iff.mpr htop.2.2
  exact ⟨hval, htop.1, Nat.card_unique⟩
/-- First closed ground inhabitant theorem for `KlingenValuationIdeal` (`p = 3`, `m = 2`). -/
theorem exists_klingenValuationIdeal_mod9 :
    ∃ K : KlingenValuationIdeal,
      ValidKlingenValuation K ∧ K.primeMod = 3 ∧ K.algLVal = 9 ∧ K.congruenceGen = 18 :=
  ⟨yoshidaMod9ValIdeal, yoshidaMod9_valuation_ground.1, rfl, rfl, rfl⟩
/-- Second closed ground inhabitant theorem for `KlingenValuationIdeal` (`p = 7`, `m = 1`). -/
theorem exists_klingenValuationIdeal_mod7 :
    ∃ K : KlingenValuationIdeal,
      ValidKlingenValuation K ∧ K.primeMod = 7 ∧ K.algLVal = 7 ∧ K.congruenceGen = 14 :=
  ⟨skMod7ValIdeal, skMod7_valuation_ground.1, rfl, rfl, rfl⟩
/-- **Sharpness Theorem (a) — Unit `L`-Value Obstruction**: no surjective mod-`p` congruence exists
when `η_Π` contains a unit `L ∈ Aˣ`. -/
theorem sharpness_unit_lval_no_congruence {T A B : Type*} [CommRing T] [CommRing A] [CommRing B]
    {H : HeckeOrthogonalRing T A B} (hV : ValidHeckeSplit H) {L : A} (hU : IsUnit L)
    (hle : Ideal.span {L} ≤ cuspCongruenceIdeal H) {p : ℕ} (hp : 2 ≤ p) :
    cuspCongruenceIdeal H = ⊤ ∧
      ¬∃ q : (T ⧸ cohomCongruenceIdeal H) →+* ZMod p, Function.Surjective q := by
  have htops := congruenceIdeal_eq_top_of_isUnit hV hU hle
  refine ⟨htops.1, fun ⟨q, hsurj⟩ => ?_⟩
  have hsub : Subsingleton (T ⧸ cohomCongruenceIdeal H) :=
    Ideal.Quotient.subsingleton_iff.mpr htops.2.2
  have hfact : Fact (1 < p) := ⟨by omega⟩
  exact not_subsingleton (ZMod p) hsurj.subsingleton
/-- Non-reduced thickened Hecke ring on `ZMod 7 × ZMod 49` with nilpotent `(0, 7)`. -/
def thickenedNilpotentHecke : HeckeOrthogonalRing (ZMod 7 × ZMod 49) (ZMod 7) (ZMod 7) where
  cuspProj := RingHom.fst (ZMod 7) (ZMod 49)
  endoProj := (ZMod.castHom (by decide : 7 ∣ 49) (ZMod 7)).comp (RingHom.snd (ZMod 7) (ZMod 49))
/-- Square-zero nilpotent `(0, 7)` inside `I_Π ⊓ I_endo` of `thickenedNilpotentHecke`. -/
theorem thickenedNilpotentHecke_nilpotent :
    ((0 : ZMod 7), (7 : ZMod 49)) ∈
        cuspKernelIdeal thickenedNilpotentHecke ⊓ endoKernelIdeal thickenedNilpotentHecke ∧
      ((0 : ZMod 7), (7 : ZMod 49)) ≠ 0 ∧ ((0 : ZMod 7), (7 : ZMod 49)) ^ 2 = 0 := by
  refine ⟨⟨?_, ?_⟩, by decide, by decide⟩
  · change thickenedNilpotentHecke.cuspProj (0, 7) = 0
    rfl
  · change thickenedNilpotentHecke.endoProj (0, 7) = 0
    decide
/-- **Sharpness Theorem (b) — Non-Reduced Nilpotent Thickening Breaks Annihilator Duality**. -/
theorem sharpness_nilpotent_hecke_annihilator :
    Function.Surjective thickenedNilpotentHecke.cuspProj ∧
      Function.Surjective thickenedNilpotentHecke.endoProj ∧
      (endoCongruenceIdeal thickenedNilpotentHecke).annihilator = ⊥ ∧
      (cuspKernelIdeal thickenedNilpotentHecke).annihilator ≠
        endoKernelIdeal thickenedNilpotentHecke := by
  have hs₁ : Function.Surjective thickenedNilpotentHecke.cuspProj := Prod.fst_surjective
  have hs₂ : Function.Surjective thickenedNilpotentHecke.endoProj :=
    (ZMod.castHom_surjective (by decide : 7 ∣ 49)).comp Prod.snd_surjective
  have hbot : (endoCongruenceIdeal thickenedNilpotentHecke).annihilator = ⊥ := by
    rw [eq_bot_iff]
    intro b hb
    rw [Submodule.mem_annihilator] at hb
    have h1c : ((0 : ZMod 7), (1 : ZMod 49)) ∈ cuspKernelIdeal thickenedNilpotentHecke :=
      (mem_cuspKernelIdeal_iff _ _).mpr rfl
    have h1e : (1 : ZMod 7) ∈ endoCongruenceIdeal thickenedNilpotentHecke :=
      Ideal.mem_map_of_mem thickenedNilpotentHecke.endoProj h1c
    have hb0 : b • (1 : ZMod 7) = 0 := hb 1 h1e
    rw [smul_eq_mul, mul_one] at hb0
    rwa [Submodule.mem_bot]
  refine ⟨hs₁, hs₂, hbot, fun heq => ?_⟩
  have hm : ((0 : ZMod 7), (7 : ZMod 49)) ∈ endoKernelIdeal thickenedNilpotentHecke :=
    thickenedNilpotentHecke_nilpotent.1.2
  rw [← heq, Submodule.mem_annihilator] at hm
  have h1c : ((0 : ZMod 7), (1 : ZMod 49)) ∈ cuspKernelIdeal thickenedNilpotentHecke :=
    (mem_cuspKernelIdeal_iff _ _).mpr rfl
  have hmul : ((0 : ZMod 7), (7 : ZMod 49)) • ((0 : ZMod 7), (1 : ZMod 49)) = 0 := hm _ h1c
  rw [smul_eq_mul] at hmul
  revert hmul
  decide
/-- Exact polynomial defect measuring failure of Yoshida factorization for `d₁ ≠ d₂`. -/
theorem gl2HeckePoly_mul_sub_spinor {R : Type*} [CommRing R] (t₁ d₁ t₂ d₂ : R) :
    gl2HeckePoly t₁ d₁ * gl2HeckePoly t₂ d₂ -
        spinorHeckePoly (t₁ + t₂) (d₁ + d₂ + t₁ * t₂) d₁ =
      -C (d₂ - d₁) * (C t₁ * X - C d₁) := by
  rw [gl2HeckePoly, gl2HeckePoly, spinorHeckePoly]
  simp only [map_sub, map_add, map_mul, map_pow]
  ring
/-- **Sharpness Theorem (c.1) — Mismatched Similitude Obstruction Over Integral Domains**. -/
theorem sharpness_mismatched_similitude {R : Type*} [CommRing R] [IsDomain R]
    {t₁ d₁ t₂ d₂ : R} (hd : d₁ ≠ d₂) (hnondeg : t₁ ≠ 0 ∨ d₁ ≠ 0) :
    gl2HeckePoly t₁ d₁ * gl2HeckePoly t₂ d₂ ≠
      spinorHeckePoly (t₁ + t₂) (d₁ + d₂ + t₁ * t₂) d₁ := by
  intro heq
  have hdiff := gl2HeckePoly_mul_sub_spinor t₁ d₁ t₂ d₂
  rw [heq, sub_self] at hdiff
  have hzero : C (d₂ - d₁) * (C t₁ * X - C d₁) = 0 := by
    rw [← neg_eq_zero, ← neg_mul]
    exact hdiff.symm
  rcases mul_eq_zero.mp hzero with hc0 | hlin0
  · exact hd (sub_eq_zero.mp (C_inj.mp (by rw [hc0, map_zero]))).symm
  · rcases hnondeg with ht₁ | hd₁
    · exact ht₁ (by simpa using congr_arg (fun p : Polynomial R => p.coeff 1) hlin0)
    · exact hd₁ (by simpa using congr_arg (fun p : Polynomial R => p.coeff 0) hlin0)
/-- **Sharpness Theorem (c.2) — Universal Similitude Obstruction Over `ℤ`**. -/
theorem sharpness_no_spinor_mismatched_int (a b ν : ℤ) :
    gl2HeckePoly (0 : ℤ) 1 * gl2HeckePoly 1 2 ≠ spinorHeckePoly a b ν := by
  intro heq
  have h0 := congr_arg (Polynomial.eval 0) heq
  rw [Polynomial.eval_mul, eval_gl2HeckePoly, eval_gl2HeckePoly, eval_spinorHeckePoly] at h0
  have hsq : ν ^ 2 = 2 := by linarith
  have hcases : ν ≤ -2 ∨ ν = -1 ∨ ν = 0 ∨ ν = 1 ∨ 2 ≤ ν := by omega
  rcases hcases with hle | rfl | rfl | rfl | hge
  · nlinarith
  · omega
  · omega
  · omega
  · nlinarith

end GroundAndSharpness

end NumberTheory.GaloisDeformation.SiegelCongruIdeal
