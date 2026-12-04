module

public import PaperLib.RingTheory.FrobeniusSplitting.Basic
public import PaperLib.RingTheory.FrobeniusSplitting.BracketPower
public import PaperLib.RingTheory.Frobenius.Perfect.Etale
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import Mathlib.RingTheory.AdicCompletion.Topology
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.RingTheory.MatlisDuality.Endomorphism
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Purity of Frobenius, Cyclic Purity, Regular Rings, and Complete Local Equivalence

For a prime `p` and commutative ring `R` with `(p : R) = 0` (`R₀ := PaperLib.FrobeniusBase R p hp`),
applying `Algebra.IsLinearlySplit`, `Algebra.IsPure`, and `RingHom.IsCyclicallyPure` to Frobenius
`F_R : R₀ → R` (`a ↦ a ^ p`) yields Frobenius splitting, `F`-purity (`Ring.IsFPure`), and cyclic
`F`-purity (`Ring.IsCyclicallyFPure`). We establish:

1. **`Ring.IsFPure` and `Ring.IsCyclicallyFPure`**: `Algebra.IsPure`, `RingHom.IsCyclicallyPure`,
   and cyclic base-change (`Ring.frobeniusBaseTensorQuotientEquiv`,
   `Ring.isCyclicallyFPure_iff_tmul_one_injective_quotient`) characterizations, bracket-power laws
   `x ^ (p ^ e) ∈ I.bracketPow (p ^ e) ↔ x ∈ I`, and `RingEquiv` invariance.
2. **Retraction equivalence, hierarchy, descent, and localization**:
   `TauCeti.FrobeniusSplitting.frobeniusBaseRetractionEquiv`,
   `Ring.isFrobeniusSplit_iff_isLinearlySplit_frobeniusBase`, the hierarchy
   `(PerfectRing R p ∧ (p : R) = 0) → IsFrobeniusSplit → IsFPure → IsCyclicallyFPure → IsReduced`,
   pure and cyclically pure descent, and localization permanence.
3. **Kunz's regular-ring purity and complete local equivalence**: `(frobenius R p).FaithfullyFlat`
   and `Ring.IsFPure` on regular rings, `Module.Free` and `Ring.IsFrobeniusSplit` on `F`-finite
   regular local rings, and `Algebra.IsPure A B ↔ Algebra.IsLinearlySplit A B` with
   `Ring.IsFPure R p ↔ Ring.IsFrobeniusSplit R p` over complete Noetherian local rings.
4. **Separation witnesses**: `Polynomial (ZMod p)` and `CuspidalCubicRing p`.

## Main declarations

* `Algebra.IsPure.of_ringEquiv`, `Ring.IsFPure`, `Ring.isFPure_iff`, `Ring.IsFPure.of_subsingleton`,
  `RingEquiv.isFPure_iff`, `Ring.IsCyclicallyFPure`, `Ring.isCyclicallyFPure_iff`,
  `Ring.IsCyclicallyFPure.pow_mem_bracketPow_iff`,
  `Ring.IsCyclicallyFPure.pow_mem_bracketPow_pow_iff`,
  `Ring.isCyclicallyFPure_iff_forall_pow_mem_bracketPow`,
  `Ring.map_algebraMap_frobeniusBase_eq_comap_bracketPow`, `Ring.frobeniusBaseTensorQuotientEquiv`,
  `Ring.IsCyclicallyFPure.tmul_one_injective_quotient`,
  `Ring.isCyclicallyFPure_iff_tmul_one_injective_quotient`,
  `Ring.IsCyclicallyFPure.of_subsingleton`, `RingEquiv.isCyclicallyFPure_iff`.
* `TauCeti.FrobeniusSplitting.frobeniusBaseRetractionEquiv`, `Algebra.IsPure.baseChange`,
  `Ring.isFrobeniusSplit_iff_isLinearlySplit_frobeniusBase`, `Ring.IsFrobeniusSplit.isFPure`,
  `Ring.IsFPure.isCyclicallyFPure`, `Ring.IsCyclicallyFPure.isReduced`,
  `Algebra.IsPure.of_tower_left`, `Ring.IsFPure.of_isPure`, `Ring.IsFPure.of_isLinearlySplit`,
  `Ring.IsFPure.of_faithfullyFlat`, `Ring.IsCyclicallyFPure.of_isCyclicallyPure`,
  `Ring.IsFPure.of_isLocalization`, `Ring.IsCyclicallyFPure.of_isLocalization`.
* `IsRegularRing.faithfullyFlat_frobenius`, `IsRegularRing.faithfullyFlat_frobeniusBase`,
  `IsRegularRing.isFPure`, `IsRegularLocalRing.free_frobeniusBase_of_finite`,
  `IsRegularLocalRing.isFrobeniusSplit_of_finite_frobenius`,
  `IsLocalRing.isPure_iff_isLinearlySplit_of_isAdicComplete`,
  `IsLocalRing.isFPure_iff_isFrobeniusSplit_of_isAdicComplete`.
* `Polynomial.not_perfectRing_zmod`, `Polynomial.isFrobeniusSplit_and_not_perfectRing_zmod`,
  `CuspidalCubicRing`, `CuspidalCubicRing.instIsDomain`,
  `CuspidalCubicRing.y_pow_mem_bracketPow_span_x`, `CuspidalCubicRing.y_notMem_span_x`,
  `CuspidalCubicRing.not_isCyclicallyFPure`, `CuspidalCubicRing.not_isFPure`,
  `CuspidalCubicRing.not_isFrobeniusSplit`.
-/

@[expose] public section

open scoped TensorProduct
universe u v w z

/-! ### 1. `Ring.IsFPure` and `Ring.IsCyclicallyFPure` -/

/-- Transport `Algebra.IsPure` across a commuting square of ring isomorphisms `eA : A ≃+* A'` and
`eB : B ≃+* B'`. -/
theorem Algebra.IsPure.of_ringEquiv {A : Type u} {B : Type v} {A' : Type w} {B' : Type z}
    [CommRing A] [CommRing B] [Algebra A B] [CommRing A'] [CommRing B'] [Algebra A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (hcomm : ∀ a : A, algebraMap A' B' (eA a) = eB (algebraMap A B a))
    [Algebra.IsPure A B] : Algebra.IsPure A' B' where
  tmul_one_injective_univ M' _ _ _ _ hm := by
    let _ : Module A M' := Module.compHom M' eA.toRingHom
    let fB : B' →ₛₗ[eA.symm.toRingHom] B :=
      { toFun := eB.symm, map_add' := map_add eB.symm
        map_smul' a' b' := by
          rw [Algebra.smul_def, map_mul]
          change eB.symm (algebraMap A' B' a') * eB.symm b' = eA.symm a' • eB.symm b'
          rw [Algebra.smul_def, ← eA.apply_symm_apply a', hcomm, eB.symm_apply_apply,
            eA.symm_apply_apply] }
    let fM : M' →ₛₗ[eA.symm.toRingHom] M' :=
      { toFun := _root_.id, map_add' _ _ := rfl
        map_smul' a' m := by change a' • m = eA (eA.symm a') • m; rw [eA.apply_symm_apply] }
    exact Algebra.IsPure.tmul_one_injective A B M' <| by
      simpa only [_root_.TensorProduct.map_tmul, fB, fM, LinearMap.coe_mk, AddHom.coe_mk, map_one,
        id_eq] using congrArg (_root_.TensorProduct.map fB fM) hm

namespace Ring

section Definitions

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]

/-- Mixin asserting `F`-purity of `R` at `p`: `(p : R) = 0` and `R` is pure over `FrobeniusBase`. -/
class IsFPure : Prop where
  /-- Vanishing of `(p : R)`, allowing both characteristic-`p` rings and the zero ring. -/
  char_eq_zero : (p : R) = 0
  /-- Universal module injectivity of `R` over `FrobeniusBase R p char_eq_zero`. -/
  isPure_frobeniusBase : Algebra.IsPure (PaperLib.FrobeniusBase R p char_eq_zero) R

/-- Characterization of `Ring.IsFPure R p`: `(p : R) = 0` and `R` is pure over `FrobeniusBase`. -/
@[grind =]
theorem isFPure_iff :
    IsFPure R p ↔ ∃ hp : (p : R) = 0, Algebra.IsPure (PaperLib.FrobeniusBase R p hp) R :=
  ⟨fun h ↦ ⟨h.char_eq_zero, h.isPure_frobeniusBase⟩, fun ⟨hp, hpure⟩ ↦ ⟨hp, hpure⟩⟩

/-- When `Ring.IsFPure R p` holds, `R` is pure over `PaperLib.FrobeniusBase R p hp` for any `hp`. -/
theorem IsFPure.isPure_frobeniusBase_of_eq [IsFPure R p] (hp : (p : R) = 0) :
    Algebra.IsPure (PaperLib.FrobeniusBase R p hp) R :=
  Subsingleton.elim hp (IsFPure.char_eq_zero (R := R) (p := p)) ▸
    IsFPure.isPure_frobeniusBase (R := R) (p := p)

/-- Mixin asserting cyclic `F`-purity of `R` at `p`: `(p : R) = 0` and `powRingHom` is cyclically
pure. -/
class IsCyclicallyFPure : Prop where
  /-- Vanishing of `(p : R)`, allowing both characteristic-`p` rings and the zero ring. -/
  char_eq_zero : (p : R) = 0
  /-- Cyclic purity `(I.map F_R).comap F_R = I` of `TauCeti.powRingHom R p char_eq_zero`. -/
  isCyclicallyPure_powRingHom : (TauCeti.powRingHom R p char_eq_zero).IsCyclicallyPure

/-- Characterization of `Ring.IsCyclicallyFPure R p`: `(p : R) = 0` and `powRingHom` is cyclically
pure. -/
@[grind =]
theorem isCyclicallyFPure_iff :
    IsCyclicallyFPure R p ↔ ∃ hp : (p : R) = 0, (TauCeti.powRingHom R p hp).IsCyclicallyPure :=
  ⟨fun h ↦ ⟨h.char_eq_zero, h.isCyclicallyPure_powRingHom⟩, fun ⟨hp, hcp⟩ ↦ ⟨hp, hcp⟩⟩

/-- When `Ring.IsCyclicallyFPure R p` holds, `TauCeti.powRingHom R p hp` is cyclically pure. -/
theorem IsCyclicallyFPure.isCyclicallyPure_powRingHom_of_eq [IsCyclicallyFPure R p]
    (hp : (p : R) = 0) : (TauCeti.powRingHom R p hp).IsCyclicallyPure :=
  Subsingleton.elim hp (IsCyclicallyFPure.char_eq_zero (R := R) (p := p)) ▸
    IsCyclicallyFPure.isCyclicallyPure_powRingHom (R := R) (p := p)

/-- Iterates `(TauCeti.powRingHom R p hp) ^ e` on a cyclically `F`-pure ring are cyclically pure. -/
theorem IsCyclicallyFPure.isCyclicallyPure_powRingHom_pow [IsCyclicallyFPure R p]
    (hp : (p : R) = 0) (e : ℕ) : ((TauCeti.powRingHom R p hp) ^ e).IsCyclicallyPure := by
  induction e with
  | zero => exact RingHom.IsCyclicallyPure.id R
  | succ e ih =>
    exact (show (TauCeti.powRingHom R p hp) ^ (e + 1) =
        ((TauCeti.powRingHom R p hp) ^ e).comp (TauCeti.powRingHom R p hp) from
      RingHom.ext fun x ↦ by
        rw [RingHom.comp_apply, TauCeti.powRingHom_pow_apply, TauCeti.powRingHom_apply,
          TauCeti.powRingHom_pow_apply, pow_succ', pow_mul]) ▸
      ih.comp (IsCyclicallyFPure.isCyclicallyPure_powRingHom_of_eq R p hp)

variable {R} in
/-- **Elementwise single-step bracket-power characterization** on cyclically `F`-pure rings. -/
theorem IsCyclicallyFPure.pow_mem_bracketPow_iff [IsCyclicallyFPure R p] (I : Ideal R) (x : R) :
    x ^ p ∈ I.bracketPow p ↔ x ∈ I := by
  have hp : (p : R) = 0 := IsCyclicallyFPure.char_eq_zero (R := R) (p := p)
  rw [I.bracketPow_eq_map_powRingHom hp, ← TauCeti.powRingHom_apply hp x]
  exact (IsCyclicallyFPure.isCyclicallyPure_powRingHom_of_eq R p hp).mem_map_iff I x

variable {R} in
/-- **Iterated Frobenius closure** on cyclically `F`-pure rings. -/
theorem IsCyclicallyFPure.pow_mem_bracketPow_pow_iff [IsCyclicallyFPure R p] (I : Ideal R) (e : ℕ)
    (x : R) : x ^ (p ^ e) ∈ I.bracketPow (p ^ e) ↔ x ∈ I := by
  have hp : (p : R) = 0 := IsCyclicallyFPure.char_eq_zero (R := R) (p := p)
  rw [I.bracketPow_pow_eq_map_powRingHom hp e, ← TauCeti.powRingHom_pow_apply hp e x]
  exact (IsCyclicallyFPure.isCyclicallyPure_powRingHom_pow R p hp e).mem_map_iff I x

/-- **Bracket-power characterization of `Ring.IsCyclicallyFPure`**. -/
theorem isCyclicallyFPure_iff_forall_pow_mem_bracketPow :
    IsCyclicallyFPure R p ↔
      (p : R) = 0 ∧ ∀ (I : Ideal R) (x : R), x ^ p ∈ I.bracketPow p ↔ x ∈ I := by
  refine ⟨fun _ ↦ ⟨IsCyclicallyFPure.char_eq_zero (R := R) (p := p),
      IsCyclicallyFPure.pow_mem_bracketPow_iff p⟩,
    fun ⟨hp, hall⟩ ↦ ⟨hp, fun I ↦ Ideal.ext fun x ↦ ?_⟩⟩
  rw [Ideal.mem_comap, TauCeti.powRingHom_apply, ← I.bracketPow_eq_map_powRingHom hp]
  exact hall I x

variable {R p} in
/-- Extending an ideal of `FrobeniusBase` along Frobenius gives the `p`-th bracket power. -/
theorem map_algebraMap_frobeniusBase_eq_comap_bracketPow (hp : (p : R) = 0)
    (I : Ideal (PaperLib.FrobeniusBase R p hp)) :
    I.map (algebraMap (PaperLib.FrobeniusBase R p hp) R) =
      (I.comap (↑(PaperLib.toFrobeniusBase R p hp) :
        R →+* PaperLib.FrobeniusBase R p hp)).bracketPow p := by
  rw [Ideal.bracketPow_eq_map_powRingHom hp, PaperLib.algebraMap_frobeniusBase_self_eq,
    ← Ideal.map_map]
  congr 1; refine Ideal.ext fun x ↦ ?_
  rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective
    (PaperLib.toFrobeniusBase R p hp).symm.toRingHom
    (PaperLib.toFrobeniusBase R p hp).symm.surjective]
  exact ⟨fun ⟨_, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun hx ↦
    ⟨PaperLib.toFrobeniusBase R p hp x, hx, (PaperLib.toFrobeniusBase R p hp).symm_apply_apply x⟩⟩

variable {R p} in
/-- **Cyclic base-change `R`-algebra isomorphism** (`R ⊗_{F_R} (R^{(p)} / I) ≃ R / I^{[p]}`). -/
noncomputable def frobeniusBaseTensorQuotientEquiv (hp : (p : R) = 0)
    (I : Ideal (PaperLib.FrobeniusBase R p hp)) :
    R ⊗[PaperLib.FrobeniusBase R p hp] (PaperLib.FrobeniusBase R p hp ⧸ I) ≃ₐ[R]
      R ⧸ (I.comap (↑(PaperLib.toFrobeniusBase R p hp) :
        R →+* PaperLib.FrobeniusBase R p hp)).bracketPow p :=
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).symm.trans
    (Ideal.quotientEquivAlgOfEq R (map_algebraMap_frobeniusBase_eq_comap_bracketPow hp I))

variable {R p} in
/-- Definitional formula for `Ring.frobeniusBaseTensorQuotientEquiv`. -/
theorem frobeniusBaseTensorQuotientEquiv_def (hp : (p : R) = 0)
    (I : Ideal (PaperLib.FrobeniusBase R p hp)) :
    frobeniusBaseTensorQuotientEquiv hp I =
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).symm.trans
        (Ideal.quotientEquivAlgOfEq R
          (map_algebraMap_frobeniusBase_eq_comap_bracketPow hp I)) := rfl

variable {R p} in
/-- Evaluation of `Ring.frobeniusBaseTensorQuotientEquiv` on a pure tensor `r ⊗ₜ mk I a`. -/
@[simp, grind =]
theorem frobeniusBaseTensorQuotientEquiv_tmul (hp : (p : R) = 0)
    (I : Ideal (PaperLib.FrobeniusBase R p hp)) (r : R) (a : PaperLib.FrobeniusBase R p hp) :
    frobeniusBaseTensorQuotientEquiv hp I
      (r ⊗ₜ[PaperLib.FrobeniusBase R p hp] Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk ((I.comap (↑(PaperLib.toFrobeniusBase R p hp) :
        R →+* PaperLib.FrobeniusBase R p hp)).bracketPow p) (a • r) := rfl

variable {R p} in
/-- Inverse evaluation of `Ring.frobeniusBaseTensorQuotientEquiv` on a quotient residue class. -/
@[simp, grind =]
theorem frobeniusBaseTensorQuotientEquiv_symm_mk (hp : (p : R) = 0)
    (I : Ideal (PaperLib.FrobeniusBase R p hp)) (r : R) :
    (frobeniusBaseTensorQuotientEquiv hp I).symm
      (Ideal.Quotient.mk ((I.comap (↑(PaperLib.toFrobeniusBase R p hp) :
        R →+* PaperLib.FrobeniusBase R p hp)).bracketPow p) r) =
      r ⊗ₜ[PaperLib.FrobeniusBase R p hp] (1 : PaperLib.FrobeniusBase R p hp ⧸ I) := rfl

/-- On a cyclically `F`-pure ring `R` at `p`, scalar extension `q ↦ (1 : R) ⊗ₜ q` is injective on
every cyclic module `PaperLib.FrobeniusBase R p hp ⧸ I`. -/
theorem IsCyclicallyFPure.tmul_one_injective_quotient [IsCyclicallyFPure R p] (hp : (p : R) = 0)
    (I : Ideal (PaperLib.FrobeniusBase R p hp)) :
    Function.Injective
      (fun q : PaperLib.FrobeniusBase R p hp ⧸ I ↦
        (1 : R) ⊗ₜ[PaperLib.FrobeniusBase R p hp] q) := by
  intro q₁ q₂ hq
  obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
  obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
  obtain ⟨x₁, rfl⟩ := (PaperLib.toFrobeniusBase R p hp).surjective a₁
  obtain ⟨x₂, rfl⟩ := (PaperLib.toFrobeniusBase R p hp).surjective a₂
  have heq := congrArg (frobeniusBaseTensorQuotientEquiv hp I) hq
  simp only [frobeniusBaseTensorQuotientEquiv_tmul, PaperLib.toFrobeniusBase_smul_self, mul_one,
    Ideal.Quotient.eq] at heq ⊢
  rw [← TauCeti.powRingHom_apply hp x₁, ← TauCeti.powRingHom_apply hp x₂, ← map_sub,
    TauCeti.powRingHom_apply, IsCyclicallyFPure.pow_mem_bracketPow_iff p] at heq
  simpa [Ideal.mem_comap] using heq

/-- **Cyclic-module tensor-injectivity characterization of `Ring.IsCyclicallyFPure`**: `R` is
cyclically `F`-pure at `p` iff `(p : R) = 0` and `q ↦ (1 : R) ⊗ₜ q` is injective on every cyclic
`FrobeniusBase`-module `FrobeniusBase R p hp ⧸ I`. -/
theorem isCyclicallyFPure_iff_tmul_one_injective_quotient :
    IsCyclicallyFPure R p ↔
      ∃ hp : (p : R) = 0, ∀ I : Ideal (PaperLib.FrobeniusBase R p hp),
        Function.Injective
          (fun q : PaperLib.FrobeniusBase R p hp ⧸ I ↦
            (1 : R) ⊗ₜ[PaperLib.FrobeniusBase R p hp] q) := by
  refine ⟨fun h ↦
    ⟨h.char_eq_zero, IsCyclicallyFPure.tmul_one_injective_quotient R p h.char_eq_zero⟩,
    fun ⟨hp, hinj⟩ ↦ ?_⟩
  rw [isCyclicallyFPure_iff_forall_pow_mem_bracketPow]
  refine ⟨hp, fun J x ↦ ⟨fun hxp ↦ ?_, fun hx ↦ Ideal.pow_mem_bracketPow hx p⟩⟩
  let I : Ideal (PaperLib.FrobeniusBase R p hp) :=
    J.comap (PaperLib.toFrobeniusBase R p hp).symm.toRingHom
  have hIJ : I.comap (↑(PaperLib.toFrobeniusBase R p hp) :
      R →+* PaperLib.FrobeniusBase R p hp) = J := by ext y; simp [I]
  have htmul : (1 : R) ⊗ₜ[PaperLib.FrobeniusBase R p hp]
      Ideal.Quotient.mk I (PaperLib.toFrobeniusBase R p hp x) =
      (1 : R) ⊗ₜ[PaperLib.FrobeniusBase R p hp] Ideal.Quotient.mk I 0 := by
    apply (frobeniusBaseTensorQuotientEquiv hp I).injective
    rw [frobeniusBaseTensorQuotientEquiv_tmul, frobeniusBaseTensorQuotientEquiv_tmul,
      PaperLib.toFrobeniusBase_smul_self, mul_one, zero_smul, hIJ, Ideal.Quotient.eq, sub_zero]
    exact hxp
  have hq := hinj I htmul; rw [Ideal.Quotient.eq, sub_zero] at hq; simpa [I] using hq

variable {R p} in
/-- Every subsingleton commutative ring is `F`-pure at every prime `p`. -/
instance IsFPure.of_subsingleton [Subsingleton R] : IsFPure R p :=
  have hp : (p : R) = 0 := Subsingleton.elim _ _
  { char_eq_zero := hp
    isPure_frobeniusBase.tmul_one_injective_univ M _ _ m₁ m₂ _ := by
      have h0 : (0 : PaperLib.FrobeniusBase R p hp) = 1 :=
        (PaperLib.toFrobeniusBase R p hp).symm.injective (Subsingleton.elim _ _)
      have hm (m : M) : m = 0 := by
        rw [← one_smul (PaperLib.FrobeniusBase R p hp) m, ← h0, zero_smul]
      exact (hm m₁).trans (hm m₂).symm }

variable {R p} in
/-- Every subsingleton commutative ring is cyclically `F`-pure at every prime `p`. -/
instance IsCyclicallyFPure.of_subsingleton [Subsingleton R] : IsCyclicallyFPure R p where
  char_eq_zero := Subsingleton.elim _ _
  isCyclicallyPure_powRingHom _ := Subsingleton.elim _ _

end Definitions

end Ring

private lemma isFPure_of_ringEquiv {A : Type u} {B : Type v} [CommRing A] [CommRing B] {p : ℕ}
    [Fact p.Prime] (f : A ≃+* B) (hA : Ring.IsFPure A p) : Ring.IsFPure B p := by
  have hpA : (p : A) = 0 := hA.char_eq_zero
  have hpB : (p : B) = 0 := by rw [← map_natCast f p, hpA, map_zero]
  have _ : Algebra.IsPure (PaperLib.FrobeniusBase A p hpA) A := hA.isPure_frobeniusBase
  let eBase : PaperLib.FrobeniusBase A p hpA ≃+* PaperLib.FrobeniusBase B p hpB :=
    (PaperLib.toFrobeniusBase A p hpA).symm.trans (f.trans (PaperLib.toFrobeniusBase B p hpB))
  refine ⟨hpB, Algebra.IsPure.of_ringEquiv eBase f fun a₀ ↦ ?_⟩
  rw [PaperLib.algebraMap_frobeniusBase_self, PaperLib.algebraMap_frobeniusBase_self, map_pow]
  simp [eBase]

/-- Ring isomorphisms preserve `Ring.IsFPure` across universes. -/
theorem RingEquiv.isFPure_iff {R : Type u} {S : Type v} [CommRing R] [CommRing S] {p : ℕ}
    [Fact p.Prime] (e : R ≃+* S) : Ring.IsFPure R p ↔ Ring.IsFPure S p :=
  ⟨isFPure_of_ringEquiv e, isFPure_of_ringEquiv e.symm⟩

private lemma isCyclicallyFPure_of_ringEquiv {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    {p : ℕ} [Fact p.Prime] (f : A ≃+* B) (hA : Ring.IsCyclicallyFPure A p) :
    Ring.IsCyclicallyFPure B p := by
  have hpA : (p : A) = 0 := hA.char_eq_zero
  have hpB : (p : B) = 0 := by rw [← map_natCast f p, hpA, map_zero]
  have hcomm : (TauCeti.powRingHom B p hpB).comp f.toRingHom =
      f.toRingHom.comp (TauCeti.powRingHom A p hpA) := RingHom.ext fun a ↦ by simp [map_pow]
  have hcp : ((TauCeti.powRingHom B p hpB).comp f.toRingHom).IsCyclicallyPure :=
    hcomm ▸ f.isCyclicallyPure.comp hA.isCyclicallyPure_powRingHom
  exact ⟨hpB, by
    simpa only [RingHom.comp_assoc, RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.comp_id] using
      hcp.comp f.symm.isCyclicallyPure⟩

/-- Ring isomorphisms preserve `Ring.IsCyclicallyFPure` across universes. -/
theorem RingEquiv.isCyclicallyFPure_iff {R : Type u} {S : Type v} [CommRing R] [CommRing S] {p : ℕ}
    [Fact p.Prime] (e : R ≃+* S) : Ring.IsCyclicallyFPure R p ↔ Ring.IsCyclicallyFPure S p :=
  ⟨isCyclicallyFPure_of_ringEquiv e, isCyclicallyFPure_of_ringEquiv e.symm⟩

/-! ### 2. Linear retraction characterization, hierarchy, pure descent, and localization -/

namespace TauCeti.FrobeniusSplitting

section RetractionEquiv

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]

/-- View `σ : FrobeniusSplitting R p` as a `FrobeniusBase R p hp`-linear form sending `1 ↦ 1`. -/
noncomputable def toFrobeniusBaseLinearMap (hp : (p : R) = 0) (σ : FrobeniusSplitting R p) :
    R →ₗ[PaperLib.FrobeniusBase R p hp] PaperLib.FrobeniusBase R p hp where
  toFun r := PaperLib.toFrobeniusBase R p hp (σ r)
  map_add' x y := by rw [map_add, map_add]
  map_smul' a₀ b := by
    obtain ⟨a, rfl⟩ := (PaperLib.toFrobeniusBase R p hp).surjective a₀
    rw [PaperLib.toFrobeniusBase_smul_self hp, σ.map_pow_mul, map_mul, RingHom.id_apply,
      smul_eq_mul]

/-- Evaluation formula for `TauCeti.FrobeniusSplitting.toFrobeniusBaseLinearMap`. -/
@[simp, grind =]
theorem toFrobeniusBaseLinearMap_apply (hp : (p : R) = 0) (σ : FrobeniusSplitting R p) (r : R) :
    toFrobeniusBaseLinearMap hp σ r = PaperLib.toFrobeniusBase R p hp (σ r) := rfl

/-- Normalization at `1` for `TauCeti.FrobeniusSplitting.toFrobeniusBaseLinearMap`. -/
@[grind =]
theorem toFrobeniusBaseLinearMap_one (hp : (p : R) = 0) (σ : FrobeniusSplitting R p) :
    toFrobeniusBaseLinearMap hp σ 1 = 1 := by rw [toFrobeniusBaseLinearMap_apply, map_one, map_one]

/-- Construct a `FrobeniusSplitting R p` from a normalized `FrobeniusBase`-linear form `φ 1 = 1`. -/
noncomputable def ofFrobeniusBaseLinearMap (hp : (p : R) = 0)
    (φ : R →ₗ[PaperLib.FrobeniusBase R p hp] PaperLib.FrobeniusBase R p hp) (hφ : φ 1 = 1) :
    FrobeniusSplitting R p where
  char_eq_zero := hp
  toAddMonoidHom := (PaperLib.toFrobeniusBase R p hp).symm.toAddMonoidHom.comp φ.toAddMonoidHom
  map_pow_mul' a b := by
    change (PaperLib.toFrobeniusBase R p hp).symm (φ (a ^ p * b)) =
      a * (PaperLib.toFrobeniusBase R p hp).symm (φ b)
    rw [← PaperLib.toFrobeniusBase_smul_self hp a b, map_smul, smul_eq_mul, map_mul,
      RingEquiv.symm_apply_apply]
  map_one' := by change (PaperLib.toFrobeniusBase R p hp).symm (φ 1) = 1; rw [hφ, map_one]

/-- Evaluation formula for `TauCeti.FrobeniusSplitting.ofFrobeniusBaseLinearMap`. -/
@[simp, grind =]
theorem ofFrobeniusBaseLinearMap_apply (hp : (p : R) = 0)
    (φ : R →ₗ[PaperLib.FrobeniusBase R p hp] PaperLib.FrobeniusBase R p hp) (hφ : φ 1 = 1) (r : R) :
    ofFrobeniusBaseLinearMap hp φ hφ r = (PaperLib.toFrobeniusBase R p hp).symm (φ r) := rfl

/-- **Linear retraction characterization of Frobenius splittings** over `FrobeniusBase R p hp`. -/
noncomputable def frobeniusBaseRetractionEquiv (hp : (p : R) = 0) :
    FrobeniusSplitting R p ≃
      { φ : R →ₗ[PaperLib.FrobeniusBase R p hp] PaperLib.FrobeniusBase R p hp // φ 1 = 1 } where
  toFun σ := ⟨toFrobeniusBaseLinearMap hp σ, toFrobeniusBaseLinearMap_one hp σ⟩
  invFun φ := ofFrobeniusBaseLinearMap hp φ.1 φ.2
  left_inv σ := by ext r; simp
  right_inv φ := by ext r; simp

/-- Definitional formula for `TauCeti.FrobeniusSplitting.frobeniusBaseRetractionEquiv`. -/
theorem frobeniusBaseRetractionEquiv_def (hp : (p : R) = 0) (σ : FrobeniusSplitting R p) :
    (frobeniusBaseRetractionEquiv hp σ).1 = toFrobeniusBaseLinearMap hp σ := rfl

/-- Evaluation formula for `TauCeti.FrobeniusSplitting.frobeniusBaseRetractionEquiv`. -/
@[simp, grind =]
theorem frobeniusBaseRetractionEquiv_apply_coe (hp : (p : R) = 0) (σ : FrobeniusSplitting R p)
    (r : R) :
    (frobeniusBaseRetractionEquiv hp σ :
      R →ₗ[PaperLib.FrobeniusBase R p hp] PaperLib.FrobeniusBase R p hp) r =
        PaperLib.toFrobeniusBase R p hp (σ r) := rfl

/-- Inverse evaluation formula for `TauCeti.FrobeniusSplitting.frobeniusBaseRetractionEquiv`. -/
@[simp, grind =]
theorem frobeniusBaseRetractionEquiv_symm_apply (hp : (p : R) = 0)
    (φ : { φ : R →ₗ[PaperLib.FrobeniusBase R p hp] PaperLib.FrobeniusBase R p hp // φ 1 = 1 })
    (r : R) : (frobeniusBaseRetractionEquiv hp).symm φ r =
      (PaperLib.toFrobeniusBase R p hp).symm (φ.1 r) := rfl

end RetractionEquiv

end TauCeti.FrobeniusSplitting

namespace Ring

/-- When `(p : R) = 0`, `R` is Frobenius split at `p` iff linearly split over `FrobeniusBase`. -/
theorem isFrobeniusSplit_iff_isLinearlySplit_frobeniusBase {R : Type u} [CommRing R] {p : ℕ}
    [Fact p.Prime] (hp : (p : R) = 0) :
    IsFrobeniusSplit R p ↔ Algebra.IsLinearlySplit (PaperLib.FrobeniusBase R p hp) R := by
  rw [isFrobeniusSplit_iff, Algebra.isLinearlySplit_iff_exists_apply_one_eq_one, ← nonempty_subtype]
  exact (TauCeti.FrobeniusSplitting.frobeniusBaseRetractionEquiv hp).nonempty_congr

/-- **Hierarchy step 2 → 3**: every Frobenius-split commutative ring at `p` is `F`-pure at `p`. -/
instance IsFrobeniusSplit.isFPure {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]
    [IsFrobeniusSplit R p] : IsFPure R p := by
  have hp : (p : R) = 0 := IsFrobeniusSplit.char_eq_zero R p
  have _ : Algebra.IsLinearlySplit (PaperLib.FrobeniusBase R p hp) R :=
    (isFrobeniusSplit_iff_isLinearlySplit_frobeniusBase hp).mp ‹_›
  exact ⟨hp, inferInstance⟩

/-- **Hierarchy step 3 → 4**: every `F`-pure commutative ring at `p` is cyclically `F`-pure. -/
instance IsFPure.isCyclicallyFPure {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]
    [IsFPure R p] : IsCyclicallyFPure R p := by
  have hp : (p : R) = 0 := IsFPure.char_eq_zero (R := R) (p := p)
  let R₀ := PaperLib.FrobeniusBase R p hp
  have _ : Algebra.IsPure R₀ R := IsFPure.isPure_frobeniusBase_of_eq R p hp
  have hpow : TauCeti.powRingHom R p hp =
      (algebraMap R₀ R).comp (PaperLib.toFrobeniusBase R p hp).toRingHom := by ext r; simp [R₀]
  exact ⟨hp, hpow ▸ (Algebra.IsPure.isCyclicallyPure_algebraMap R₀ R).comp
    (PaperLib.toFrobeniusBase R p hp).isCyclicallyPure⟩

/-- On a cyclically `F`-pure commutative ring at `p`, `x ↦ x ^ p` is injective. -/
theorem IsCyclicallyFPure.pow_injective {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime]
    [IsCyclicallyFPure R p] : Function.Injective (fun x : R ↦ x ^ p) := fun _ _ hxy ↦
  (IsCyclicallyFPure.isCyclicallyPure_powRingHom (R := R) (p := p)).injective
    (by simpa only [TauCeti.powRingHom_apply] using hxy)

/-- On a cyclically `F`-pure ring of characteristic `p`, `frobenius R p` is injective. -/
theorem IsCyclicallyFPure.frobenius_injective {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] [IsCyclicallyFPure R p] : Function.Injective (frobenius R p) := fun _ _ hxy ↦
  IsCyclicallyFPure.pow_injective p (by simpa only [frobenius_def] using hxy)

/-- **Hierarchy step 4 → 5**: every cyclically `F`-pure commutative ring is reduced. -/
theorem IsCyclicallyFPure.isReduced {R : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime]
    [IsCyclicallyFPure R p] : IsReduced R :=
  (isReduced_iff_pow_one_lt p hp.out.one_lt).mpr fun _ hx ↦
    IsCyclicallyFPure.pow_injective p (by simpa only [zero_pow hp.out.ne_zero] using hx)

end Ring

/-- **Left-factor reflection of `Algebra.IsPure`** along a scalar tower `A → B → C`. -/
theorem Algebra.IsPure.of_tower_left (A : Type u) (B : Type v) (C : Type w) [CommRing A]
    [CommRing B] [Ring C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Algebra.IsPure A C] : Algebra.IsPure A B where
  tmul_one_injective_univ M _ _ _ _ hm :=
    Algebra.IsPure.tmul_one_injective A C M <| by
      simpa only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul] using
        congrArg (fun z : B ⊗[A] M ↦
          TensorProduct.AlgebraTensorModule.cancelBaseChange A B B C M ((1 : C) ⊗ₜ[B] z)) hm

/-- **Base-change stability of `Algebra.IsPure`**: `C ⊗[A] B` is pure over `C`. -/
theorem Algebra.IsPure.baseChange (A : Type u) (B : Type v) (C : Type w) [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra A C] [Algebra.IsPure A B] :
    Algebra.IsPure C (C ⊗[A] B) where
  tmul_one_injective_univ N _ _ _ _ hn := by
    let _ : Module A N := Module.compHom N (algebraMap A C)
    have _ : IsScalarTower A C N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let φ : (C ⊗[A] B) ⊗[C] N → B ⊗[A] N := fun z ↦
      _root_.TensorProduct.comm A N B
        (TensorProduct.AlgebraTensorModule.cancelBaseChange A C C N B
          (_root_.TensorProduct.comm C (C ⊗[A] B) N z))
    have hφ (x : N) : φ ((1 : C ⊗[A] B) ⊗ₜ[C] x) = (1 : B) ⊗ₜ[A] x := by
      simp [φ, Algebra.TensorProduct.one_def]
    exact Algebra.IsPure.tmul_one_injective A B N (by simpa only [hφ] using congrArg φ hn)

namespace Ring

section Descent

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime]

/-- **Pure descent of `F`-purity**: pure `R`-algebras descend `Ring.IsFPure` from `S` to `R`. -/
theorem IsFPure.of_isPure [Algebra R S] [Algebra.IsPure R S] [IsFPure S p] : IsFPure R p := by
  have hpS : (p : S) = 0 := IsFPure.char_eq_zero (R := S) (p := p)
  have hpR : (p : R) = 0 :=
    Algebra.IsPure.algebraMap_injective R S (by rw [map_natCast, hpS, map_zero])
  let R₀ := PaperLib.FrobeniusBase R p hpR; let S₀ := PaperLib.FrobeniusBase S p hpS
  have _ : Algebra.IsPure S₀ S := IsFPure.isPure_frobeniusBase_of_eq S p hpS
  let φ₀ : R₀ →+* S₀ :=
    (PaperLib.toFrobeniusBase S p hpS).toRingHom.comp
      ((algebraMap R S).comp (PaperLib.toFrobeniusBase R p hpR).symm.toRingHom)
  let _ : Algebra R₀ S₀ := φ₀.toAlgebra
  let _ : Algebra R₀ S := ((algebraMap R S).comp (algebraMap R₀ R)).toAlgebra
  have _ : IsScalarTower R₀ R S := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower R₀ S₀ S := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap R S (algebraMap R₀ R x) = algebraMap S₀ S (φ₀ x)
    rw [PaperLib.algebraMap_frobeniusBase_self, PaperLib.algebraMap_frobeniusBase_self, map_pow]
    simp [φ₀]
  have _ : Algebra.IsPure R₀ S₀ :=
    Algebra.IsPure.of_ringEquiv
      (PaperLib.toFrobeniusBase R p hpR) (PaperLib.toFrobeniusBase S p hpS)
      fun r ↦ by change φ₀ (PaperLib.toFrobeniusBase R p hpR r) = _; simp [φ₀]
  have _ : Algebra.IsPure R₀ S := Algebra.IsPure.trans R₀ S₀ S
  exact ⟨hpR, Algebra.IsPure.of_tower_left R₀ R S⟩

/-- **Linearly split descent of `F`-purity**. -/
theorem IsFPure.of_isLinearlySplit [Algebra R S] [Algebra.IsLinearlySplit R S] [IsFPure S p] :
    IsFPure R p := IsFPure.of_isPure R S p

/-- **Faithfully flat descent of `F`-purity**. -/
theorem IsFPure.of_faithfullyFlat [Algebra R S] [Module.FaithfullyFlat R S] [IsFPure S p] :
    IsFPure R p := IsFPure.of_isPure R S p

variable {R S p} in
/-- **Cyclically pure descent of cyclic `F`-purity** along `f : R →+* S`. -/
theorem IsCyclicallyFPure.of_isCyclicallyPure {f : R →+* S} (hf : f.IsCyclicallyPure)
    [IsCyclicallyFPure S p] : IsCyclicallyFPure R p := by
  have hpS : (p : S) = 0 := IsCyclicallyFPure.char_eq_zero (R := S) (p := p)
  have hpR : (p : R) = 0 := hf.injective (by rw [map_natCast, hpS, map_zero])
  have hcomm : (TauCeti.powRingHom S p hpS).comp f = f.comp (TauCeti.powRingHom R p hpR) :=
    RingHom.ext fun _ ↦ by simp [map_pow]
  exact ⟨hpR,
    .of_comp (hcomm ▸ (IsCyclicallyFPure.isCyclicallyPure_powRingHom_of_eq S p hpS).comp hf)⟩

/-- Pure extensions descend cyclic `F`-purity. -/
theorem IsCyclicallyFPure.of_isPure [Algebra R S] [Algebra.IsPure R S] [IsCyclicallyFPure S p] :
    IsCyclicallyFPure R p :=
  IsCyclicallyFPure.of_isCyclicallyPure (Algebra.IsPure.isCyclicallyPure_algebraMap R S)

end Descent

section Localization

variable {R : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime]

/-- **Localization permanence of `F`-purity** for any `[IsLocalization M S]`. -/
theorem IsFPure.of_isLocalization (M : Submonoid R) (S : Type v) [CommRing S] [Algebra R S]
    [IsLocalization M S] [IsFPure R p] : IsFPure S p := by
  have hpR : (p : R) = 0 := IsFPure.char_eq_zero (R := R) (p := p)
  have hpS : (p : S) = 0 := by rw [← map_natCast (algebraMap R S) p, hpR, map_zero]
  let R₀ := PaperLib.FrobeniusBase R p hpR; let S₀ := PaperLib.FrobeniusBase S p hpS
  have _ : Algebra.IsPure R₀ R := IsFPure.isPure_frobeniusBase_of_eq R p hpR
  let f₀ : R₀ →+* S₀ :=
    (PaperLib.toFrobeniusBase S p hpS).toRingHom.comp
      ((algebraMap R S).comp (PaperLib.toFrobeniusBase R p hpR).symm.toRingHom)
  let _ : Algebra R₀ S₀ := f₀.toAlgebra
  let g : R →+* S₀ ⊗[R₀] R := Algebra.TensorProduct.includeRight.toRingHom
  have hpow_g (r : R) : g (r ^ p) = f₀ (PaperLib.toFrobeniusBase R p hpR r) ⊗ₜ[R₀] 1 := by
    change (1 : S₀) ⊗ₜ[R₀] (r ^ p) = _
    rw [← mul_one (r ^ p), ← PaperLib.toFrobeniusBase_smul_self hpR r 1,
      ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]; rfl
  have hg_units (m : M) : IsUnit (g (m : R)) := by
    let u : S₀ := PaperLib.toFrobeniusBase S p hpS (↑(IsLocalization.map_units S m).unit⁻¹ : S)
    have hu : f₀ (PaperLib.toFrobeniusBase R p hpR (m : R)) * u = 1 := by
      simp only [f₀, u, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.symm_apply_apply, ← map_mul,
        IsUnit.mul_val_inv (IsLocalization.map_units S m), map_one]
    refine IsUnit.of_mul_eq_one (u ⊗ₜ[R₀] ((m : R) ^ (p - 1))) ?_
    change ((1 : S₀) ⊗ₜ[R₀] (m : R)) * (u ⊗ₜ[R₀] ((m : R) ^ (p - 1))) = 1
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm (m : R),
      pow_sub_one_mul hp.out.ne_zero (m : R),
      ← mul_one ((m : R) ^ p), ← PaperLib.toFrobeniusBase_smul_self hpR (m : R) 1,
      ← TensorProduct.smul_tmul, Algebra.smul_def]
    change (f₀ (PaperLib.toFrobeniusBase R p hpR (m : R)) * u) ⊗ₜ[R₀] (1 : R) = 1; rw [hu]; rfl
  let liftS : S →+* S₀ ⊗[R₀] R := IsLocalization.lift hg_units
  let _ : Algebra S (S₀ ⊗[R₀] R) := liftS.toAlgebra
  have _ : IsScalarTower S₀ S (S₀ ⊗[R₀] R) := IsScalarTower.of_algebraMap_eq fun s₀ ↦ by
    obtain ⟨a, rfl⟩ := (PaperLib.toFrobeniusBase S p hpS).surjective s₀
    obtain ⟨ra, ma, rfl⟩ := IsLocalization.exists_mk'_eq M a
    change (PaperLib.toFrobeniusBase S p hpS (IsLocalization.mk' S ra ma)) ⊗ₜ[R₀] (1 : R) =
      liftS (algebraMap S₀ S (PaperLib.toFrobeniusBase S p hpS (IsLocalization.mk' S ra ma)))
    rw [PaperLib.algebraMap_frobeniusBase_self hpS, RingEquiv.symm_apply_apply]
    apply (hg_units (ma ^ p)).mul_right_cancel
    conv_rhs => rw [show g ((ma ^ p : M) : R) = liftS (algebraMap R S ((ma ^ p : M) : R)) from
        (IsLocalization.lift_eq hg_units _).symm,
      ← map_mul, ← IsLocalization.mk'_pow, IsLocalization.mk'_spec, IsLocalization.lift_eq, hpow_g]
    rw [SubmonoidClass.coe_pow, hpow_g, Algebra.TensorProduct.tmul_mul_tmul, mul_one]; congr 1
    simp only [f₀, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.symm_apply_apply, ← map_mul, IsLocalization.mk'_spec]
  have _ : Algebra.IsPure S₀ (S₀ ⊗[R₀] R) := Algebra.IsPure.baseChange R₀ R S₀
  exact ⟨hpS, Algebra.IsPure.of_tower_left S₀ S (S₀ ⊗[R₀] R)⟩

/-- `Localization M` of an `F`-pure commutative ring `R` is `F`-pure. -/
instance instIsFPureLocalization (M : Submonoid R) [IsFPure R p] : IsFPure (Localization M) p :=
  IsFPure.of_isLocalization M (Localization M)

/-- `Localization.AtPrime P` of an `F`-pure commutative ring `R` is `F`-pure. -/
instance instIsFPureLocalizationAtPrime (P : Ideal R) [P.IsPrime] [IsFPure R p] :
    IsFPure (Localization.AtPrime P) p :=
  IsFPure.of_isLocalization P.primeCompl (Localization.AtPrime P)

/-- **Localization permanence of cyclic `F`-purity** for any `[IsLocalization M S]`. -/
theorem IsCyclicallyFPure.of_isLocalization (M : Submonoid R) (S : Type v) [CommRing S]
    [Algebra R S] [IsLocalization M S] [IsCyclicallyFPure R p] : IsCyclicallyFPure S p := by
  have hpR : (p : R) = 0 := IsCyclicallyFPure.char_eq_zero (R := R) (p := p)
  have hpS : (p : S) = 0 := by rw [← map_natCast (algebraMap R S) p, hpR, map_zero]
  refine ⟨hpS, RingHom.IsCyclicallyPure.iff_comap_map_le.mpr fun J z hz ↦ ?_⟩
  let I : Ideal R := J.under R
  have hJI : I.map (algebraMap R S) = J := IsLocalization.map_under M S J
  rw [Ideal.mem_comap, TauCeti.powRingHom_apply, ← J.bracketPow_eq_map_powRingHom hpS,
    ← hJI, ← Ideal.map_bracketPow_of_isLocalization M S I p] at hz
  obtain ⟨x, m, rfl⟩ := IsLocalization.exists_mk'_eq M z
  obtain ⟨⟨⟨y, hy⟩, s⟩, hys⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp hz
  have heqS : IsLocalization.mk' S (x ^ p) (m ^ p) = IsLocalization.mk' S y s := by
    rw [IsLocalization.mk'_pow]; exact IsLocalization.eq_mk'_iff_mul_eq.mpr hys
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists M S).mp (IsLocalization.mk'_eq_iff_eq.mp heqS)
  have hpow_eq : ((u : R) * (s : R) * x) ^ p = ((u : R) * (m : R)) ^ p * (s : R) ^ (p - 1) * y :=
    calc ((u : R) * (s : R) * x) ^ p
      _ = (u : R) ^ (p - 1) * (s : R) ^ (p - 1) * ((u : R) * ((s : R) * x ^ p)) := by
        rw [mul_pow, mul_pow, ← pow_sub_one_mul hp.out.ne_zero (u : R),
          ← pow_sub_one_mul hp.out.ne_zero (s : R)]; ring
      _ = ((u : R) * (m : R)) ^ p * (s : R) ^ (p - 1) * y := by
        rw [hu, SubmonoidClass.coe_pow, mul_pow, ← pow_sub_one_mul hp.out.ne_zero (u : R)]; ring
  have hmem_I : (u : R) * (s : R) * x ∈ I :=
    (IsCyclicallyFPure.pow_mem_bracketPow_iff p I _).mp
      (hpow_eq ▸ (I.bracketPow p).mul_mem_left _ hy)
  rw [← hJI, show IsLocalization.mk' S x m =
      IsLocalization.mk' S ((u : R) * (s : R) * x) (u * s * m) by
    rw [IsLocalization.mk'_eq_iff_eq, Submonoid.coe_mul, Submonoid.coe_mul]; congr 1; ring]
  exact (IsLocalization.mem_map_algebraMap_iff M S).mpr
    ⟨⟨⟨(u : R) * (s : R) * x, hmem_I⟩, u * s * m⟩, IsLocalization.mk'_spec S _ _⟩

/-- `Localization M` of a cyclically `F`-pure commutative ring `R` is cyclically `F`-pure. -/
instance instIsCyclicallyFPureLocalization (M : Submonoid R) [IsCyclicallyFPure R p] :
    IsCyclicallyFPure (Localization M) p :=
  IsCyclicallyFPure.of_isLocalization M (Localization M)

/-- `Localization.AtPrime P` of a cyclically `F`-pure commutative ring is cyclically `F`-pure. -/
instance instIsCyclicallyFPureLocalizationAtPrime (P : Ideal R) [P.IsPrime]
    [IsCyclicallyFPure R p] : IsCyclicallyFPure (Localization.AtPrime P) p :=
  IsCyclicallyFPure.of_isLocalization P.primeCompl (Localization.AtPrime P)

end Localization

end Ring

/-! ### 3. Regular rings, `F`-finite regular local rings, and complete local equivalence -/

namespace IsRegularRing

section Kunz

variable (R : Type u) [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] [IsRegularRing R]

/-- **Kunz's faithful-flatness theorem**: over every regular ring `R` of prime characteristic `p`,
`frobenius R p` is faithfully flat. -/
theorem faithfullyFlat_frobenius : (frobenius R p).FaithfullyFlat := by
  have : ExpChar R p := .prime hp.out
  exact RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
    ⟨TauCeti.IsRegularRing.flat_frobenius p, fun P ↦ ⟨P, PrimeSpectrum.ext <| Ideal.ext fun _ ↦
      P.2.pow_mem_iff_mem p hp.out.pos⟩⟩

/-- Over every regular ring `R` of prime characteristic `p`, `R` is faithfully flat over
`PaperLib.FrobeniusBase R p (CharP.cast_eq_zero R p)`. -/
instance faithfullyFlat_frobeniusBase :
    Module.FaithfullyFlat (PaperLib.FrobeniusBase R p (CharP.cast_eq_zero R p)) R := by
  have : ExpChar R p := .prime hp.out
  rw [← RingHom.faithfullyFlat_algebraMap_iff, PaperLib.algebraMap_frobeniusBase_self_eq,
    TauCeti.powRingHom_eq_frobenius]
  exact (RingHom.FaithfullyFlat.of_bijective
    (PaperLib.toFrobeniusBase R p (CharP.cast_eq_zero R p)).symm.bijective).comp
    (faithfullyFlat_frobenius R p)

/-- **Regular rings of prime characteristic are `F`-pure**. -/
instance isFPure : Ring.IsFPure R p := ⟨CharP.cast_eq_zero R p, inferInstance⟩

end Kunz
end IsRegularRing

namespace IsRegularLocalRing

section FFinite

private lemma module_finite_frobeniusBase_of_finite (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (hfin : (frobenius R p).Finite) :
    Module.Finite (PaperLib.FrobeniusBase R p (CharP.cast_eq_zero R p)) R := by
  have : ExpChar R p := .prime (Fact.out : p.Prime)
  refine RingHom.finite_algebraMap.mp ?_
  rw [PaperLib.algebraMap_frobeniusBase_self_eq, TauCeti.powRingHom_eq_frobenius]
  exact hfin.comp (.of_surjective _
    (PaperLib.toFrobeniusBase R p (CharP.cast_eq_zero R p)).symm.surjective)

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] [IsRegularLocalRing R]

/-- **Kunz freeness for `F`-finite regular local rings** over `FrobeniusBase`. -/
theorem free_frobeniusBase_of_finite (hfin : (frobenius R p).Finite) :
    Module.Free (PaperLib.FrobeniusBase R p (CharP.cast_eq_zero R p)) R := by
  have _ : IsLocalRing (PaperLib.FrobeniusBase R p (CharP.cast_eq_zero R p)) :=
    (PaperLib.toFrobeniusBase R p (CharP.cast_eq_zero R p)).isLocalRing
  have _ : Module.Finite (PaperLib.FrobeniusBase R p (CharP.cast_eq_zero R p)) R :=
    module_finite_frobeniusBase_of_finite R p hfin
  exact Module.free_of_flat_of_isLocalRing

/-- **`F`-finite regular local rings are Frobenius split**. -/
theorem isFrobeniusSplit_of_finite_frobenius (hfin : (frobenius R p).Finite) :
    Ring.IsFrobeniusSplit R p := by
  let hp : (p : R) = 0 := CharP.cast_eq_zero R p; let R₀ := PaperLib.FrobeniusBase R p hp
  have _ : IsLocalRing R₀ := (PaperLib.toFrobeniusBase R p hp).isLocalRing
  have _ : Module.Free R₀ R := free_frobeniusBase_of_finite R p hfin
  have _ : Module.Finite R₀ R := module_finite_frobeniusBase_of_finite R p hfin
  have _ : Algebra.IsLinearlySplit R₀ R := IsLocalRing.isLinearlySplit_of_free_of_finite R₀ R
  exact (Ring.isFrobeniusSplit_iff_isLinearlySplit_frobeniusBase hp).mpr ‹_›

end FFinite
end IsRegularLocalRing

namespace IsLocalRing

section CompleteLocalEquivalence

/-- **Hochster–Roberts / Fedder complete local purity–splitting equivalence**: over an `𝔪`-adically
complete Noetherian local ring `(A, 𝔪)`, `Algebra.IsPure A B ↔ Algebra.IsLinearlySplit A B`. -/
theorem isPure_iff_isLinearlySplit_of_isAdicComplete (A : Type u) (B : Type v) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [CommRing B] [Algebra A B] : Algebra.IsPure A B ↔ Algebra.IsLinearlySplit A B := by
  refine ⟨fun hpure ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨E, _, _, ι, hι⟩ := TauCeti.exists_isInjectiveEnvelope A (IsLocalRing.ResidueField A)
  have _ : Module.Injective A E := hι.moduleInjective
  obtain ⟨ρ, hρ⟩ := Module.Injective.extension_property A E E (B ⊗[A] E)
    { toFun e := (1 : B) ⊗ₜ[A] e, map_add' := TensorProduct.tmul_add 1
      map_smul' a x := TensorProduct.tmul_smul a (1 : B) x }
    (Algebra.IsPure.tmul_one_injective A B E) LinearMap.id
  let ψ : B →ₗ[A] Module.End A E :=
    { toFun b :=
        { toFun e := ρ (b ⊗ₜ[A] e), map_add' x y := by rw [TensorProduct.tmul_add, map_add]
          map_smul' a x := by rw [TensorProduct.tmul_smul, map_smul, RingHom.id_apply] }
      map_add' b₁ b₂ := LinearMap.ext fun e ↦ by
        change ρ ((b₁ + b₂) ⊗ₜ[A] e) = ρ (b₁ ⊗ₜ[A] e) + ρ (b₂ ⊗ₜ[A] e)
        rw [TensorProduct.add_tmul, map_add]
      map_smul' a b := LinearMap.ext fun e ↦ by
        change ρ ((a • b) ⊗ₜ[A] e) = a • ρ (b ⊗ₜ[A] e)
        rw [← TensorProduct.smul_tmul', map_smul] }
  have hψ1 : ψ 1 = LinearMap.id := LinearMap.ext fun e ↦ DFunLike.congr_fun hρ e
  refine .of_retraction_one
    ((AdicCompletion.ofLinearEquiv (IsLocalRing.maximalIdeal A) A).symm.toLinearMap.comp
      (hι.adicCompletionEquivEnd.symm.toLinearMap.comp ψ)) ?_
  have h1 : hι.adicCompletionEquivEnd (AdicCompletion.of (IsLocalRing.maximalIdeal A) A 1) =
      (1 : Module.End A E) := by ext e; simp
  change (AdicCompletion.ofLinearEquiv (IsLocalRing.maximalIdeal A) A).symm
    (hι.adicCompletionEquivEnd.symm (ψ 1)) = 1
  rw [hψ1, show (LinearMap.id : Module.End A E) = 1 from rfl, ← h1, AlgEquiv.symm_apply_apply,
    AdicCompletion.ofLinearEquiv_symm_of]

/-- **Complete local equivalence of `F`-purity and Frobenius splitting**. -/
theorem isFPure_iff_isFrobeniusSplit_of_isAdicComplete (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (p : ℕ) [Fact p.Prime] :
    Ring.IsFPure R p ↔ Ring.IsFrobeniusSplit R p := by
  refine ⟨fun hfp ↦ ?_, fun _ ↦ inferInstance⟩
  have hp : (p : R) = 0 := hfp.char_eq_zero
  let R₀ := PaperLib.FrobeniusBase R p hp; let e : R ≃+* R₀ := PaperLib.toFrobeniusBase R p hp
  have _ : IsLocalRing R₀ := e.isLocalRing
  have _ : IsNoetherianRing R₀ := isNoetherianRing_of_ringEquiv R e
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal R₀) R₀ := by
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal e, IsAdicComplete.congr_ringEquiv]; infer_instance
  have _ : Algebra.IsLinearlySplit R₀ R :=
    (isPure_iff_isLinearlySplit_of_isAdicComplete R₀ R).mp hfp.isPure_frobeniusBase
  exact (Ring.isFrobeniusSplit_iff_isLinearlySplit_frobeniusBase hp).mpr ‹_›

end CompleteLocalEquivalence
end IsLocalRing

/-! ### 4. Separation witnesses: univariate polynomial rings and the cuspidal cubic domain -/

namespace Polynomial

/-- For every prime `p`, `Polynomial (ZMod p)` is not `p`-perfect because `X` has no `p`-th root. -/
theorem not_perfectRing_zmod (p : ℕ) [hp : Fact p.Prime] :
    ¬ PerfectRing (Polynomial (ZMod p)) p := by
  intro hperf
  obtain ⟨f, hf⟩ := PerfectRing.bijective_frobenius (R := Polynomial (ZMod p)) (p := p) |>.2
    Polynomial.X
  have hnat : (f ^ p).natDegree = Polynomial.X.natDegree := congrArg Polynomial.natDegree hf
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at hnat
  exact hp.out.ne_one (Nat.eq_one_of_mul_eq_one_right hnat)

/-- **Separation witness (`IsFrobeniusSplit` vs `PerfectRing`)** on `Polynomial (ZMod p)`. -/
theorem isFrobeniusSplit_and_not_perfectRing_zmod (p : ℕ) [Fact p.Prime] :
    IsDomain (Polynomial (ZMod p)) ∧ Ring.IsFrobeniusSplit (Polynomial (ZMod p)) p ∧
      ¬ PerfectRing (Polynomial (ZMod p)) p :=
  ⟨inferInstance, .of_splitting (zmodSplitting p), not_perfectRing_zmod p⟩

end Polynomial

/-- Defining ideal `(X 1 ^ 2 - X 0 ^ 3)` of `CuspidalCubicRing p`. -/
noncomputable def cuspidalCubicRelIdeal (p : ℕ) [Fact p.Prime] :
    Ideal (MvPolynomial (Fin 2) (ZMod p)) :=
  Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ 2 - MvPolynomial.X 0 ^ 3}

/-- Definitional unfolding of `cuspidalCubicRelIdeal p`. -/
theorem cuspidalCubicRelIdeal_def (p : ℕ) [Fact p.Prime] : cuspidalCubicRelIdeal p =
    Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ 2 - MvPolynomial.X 0 ^ 3} :=
  rfl

/-- **The cuspidal cubic coordinate ring** `(ZMod p)[X, Y] ⧸ (Y ^ 2 - X ^ 3)` at a prime `p`. -/
abbrev CuspidalCubicRing (p : ℕ) [Fact p.Prime] : Type :=
  MvPolynomial (Fin 2) (ZMod p) ⧸ cuspidalCubicRelIdeal p

namespace CuspidalCubicRing

section InstancesAndGenerators

variable (p : ℕ) [hp : Fact p.Prime]

/-- Residue class `x̄` of `X 0` in `CuspidalCubicRing p`. -/
noncomputable def x : CuspidalCubicRing p :=
  Ideal.Quotient.mk (cuspidalCubicRelIdeal p) (MvPolynomial.X 0)

/-- Definitional unfolding of `CuspidalCubicRing.x p`. -/
theorem x_def : x p = Ideal.Quotient.mk (cuspidalCubicRelIdeal p) (MvPolynomial.X 0) := rfl

/-- Residue class `ȳ` of `X 1` in `CuspidalCubicRing p`. -/
noncomputable def y : CuspidalCubicRing p :=
  Ideal.Quotient.mk (cuspidalCubicRelIdeal p) (MvPolynomial.X 1)

/-- Definitional unfolding of `CuspidalCubicRing.y p`. -/
theorem y_def : y p = Ideal.Quotient.mk (cuspidalCubicRelIdeal p) (MvPolynomial.X 1) := rfl

/-- Defining cuspidal relation `y ^ 2 = x ^ 3` in `CuspidalCubicRing p`. -/
theorem y_sq_eq_x_cube : y p ^ 2 = x p ^ 3 := by
  change Ideal.Quotient.mk (cuspidalCubicRelIdeal p) (MvPolynomial.X 1 ^ 2) =
    Ideal.Quotient.mk (cuspidalCubicRelIdeal p) (MvPolynomial.X 0 ^ 3)
  rw [Ideal.Quotient.eq, cuspidalCubicRelIdeal_def]; exact Ideal.subset_span rfl

/-- Normalization homomorphism `(ZMod p)[X, Y] →ₐ[ZMod p] (ZMod p)[T]` (`X 0 ↦ T ^ 2`,
`X 1 ↦ T ^ 3`). -/
noncomputable def paramAlgHom : MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] Polynomial (ZMod p) :=
  MvPolynomial.aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3]

/-- Definitional unfolding of `CuspidalCubicRing.paramAlgHom p`. -/
theorem paramAlgHom_def :
    paramAlgHom p = MvPolynomial.aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3] := rfl

/-- `cuspidalCubicRelIdeal p` is contained in the kernel of `paramAlgHom p`. -/
theorem cuspidalCubicRelIdeal_le_ker_paramAlgHom :
    cuspidalCubicRelIdeal p ≤ RingHom.ker (paramAlgHom p).toRingHom := by
  rw [cuspidalCubicRelIdeal_def, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  change paramAlgHom p (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3) = 0
  simp only [paramAlgHom, map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- Normalization homomorphism `CuspidalCubicRing p →+* Polynomial (ZMod p)`. -/
noncomputable def toPolynomialRingHom : CuspidalCubicRing p →+* Polynomial (ZMod p) :=
  Ideal.Quotient.lift (cuspidalCubicRelIdeal p) (paramAlgHom p).toRingHom
    (cuspidalCubicRelIdeal_le_ker_paramAlgHom p)

/-- Evaluation of `toPolynomialRingHom p` on a quotient residue class. -/
theorem toPolynomialRingHom_def (z : MvPolynomial (Fin 2) (ZMod p)) :
    toPolynomialRingHom p (Ideal.Quotient.mk (cuspidalCubicRelIdeal p) z) = paramAlgHom p z := rfl

/-- `toPolynomialRingHom p` maps `x p` to `Polynomial.X ^ 2`. -/
@[simp, grind =]
theorem toPolynomialRingHom_x : toPolynomialRingHom p (x p) = Polynomial.X ^ 2 := by
  rw [x_def, toPolynomialRingHom_def, paramAlgHom_def]; simp

/-- `toPolynomialRingHom p` maps `y p` to `Polynomial.X ^ 3`. -/
@[simp, grind =]
theorem toPolynomialRingHom_y : toPolynomialRingHom p (y p) = Polynomial.X ^ 3 := by
  rw [y_def, toPolynomialRingHom_def, paramAlgHom_def]; simp

private lemma exists_mod_relIdeal (z : CuspidalCubicRing p) :
    ∃ a b : Polynomial (ZMod p), z = Polynomial.aeval (x p) a + Polynomial.aeval (x p) b * y p := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, 0, by simp [← MvPolynomial.algebraMap_eq]; rfl⟩
  | add P₁ P₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨a₁, b₁, h₁⟩; rcases ih₂ with ⟨a₂, b₂, h₂⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by rw [map_add, h₁, h₂, map_add, map_add]; ring⟩
  | mul_X P i ih =>
    rcases ih with ⟨a, b, h⟩
    fin_cases i
    · exact ⟨a * Polynomial.X, b * Polynomial.X, by
        rw [Fin.zero_eta, map_mul, h, ← x_def, map_mul, map_mul, Polynomial.aeval_X]; ring⟩
    · refine ⟨b * Polynomial.X ^ 3, a, ?_⟩
      rw [Fin.mk_one, map_mul, h, ← y_def, map_mul, map_pow, Polynomial.aeval_X]
      calc (Polynomial.aeval (x p) a + Polynomial.aeval (x p) b * y p) * y p
        _ = Polynomial.aeval (x p) b * y p ^ 2 + Polynomial.aeval (x p) a * y p := by ring
        _ = Polynomial.aeval (x p) b * x p ^ 3 + Polynomial.aeval (x p) a * y p := by
          rw [y_sq_eq_x_cube]

/-- `toPolynomialRingHom p : CuspidalCubicRing p →+* (ZMod p)[T]` is injective. -/
theorem toPolynomialRingHom_injective : Function.Injective (toPolynomialRingHom p) := by
  rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  rcases exists_mod_relIdeal p z with ⟨a, b, rfl⟩
  have hcomp (q : Polynomial (ZMod p)) :
      toPolynomialRingHom p (Polynomial.aeval (x p) q) = Polynomial.expand (ZMod p) 2 q := by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow, toPolynomialRingHom_x, map_mul, map_pow,
        Polynomial.expand_C, Polynomial.expand_X]
      congr 1; change toPolynomialRingHom p (Ideal.Quotient.mk _ (MvPolynomial.C c)) = _
      simp [toPolynomialRingHom_def, paramAlgHom]
  have hrel : Polynomial.expand (ZMod p) 2 a +
      Polynomial.expand (ZMod p) 2 b * Polynomial.X ^ 3 = 0 := by
    rwa [RingHom.mem_ker, map_add, map_mul, hcomp, hcomp, toPolynomialRingHom_y] at hz
  have hndvd (m : ℕ) : ¬ 2 ∣ 2 * m + 1 := by omega
  have ha : a = 0 := by
    ext k
    have hc := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff (2 * k)) hrel
    rw [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_expand_mul' Nat.two_pos] at hc
    have hmul0 : (Polynomial.expand (ZMod p) 2 b * Polynomial.X ^ 3).coeff (2 * k) = 0 := by
      rw [Polynomial.coeff_mul_X_pow']; split_ifs with hle
      · rw [show 2 * k - 3 = 2 * ((2 * k - 3) / 2) + 1 by omega,
          Polynomial.coeff_expand Nat.two_pos, ite_eq_right (hndvd _)]
      · rfl
    rwa [hmul0, add_zero] at hc
  have hb : b = 0 := by
    ext k
    have hc := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff (2 * k + 3)) hrel
    rwa [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_mul_X_pow,
      Polynomial.coeff_expand_mul' Nat.two_pos, show 2 * k + 3 = 2 * (k + 1) + 1 by ring,
      Polynomial.coeff_expand Nat.two_pos, ite_eq_right (hndvd (k + 1)), zero_add] at hc
  simp [ha, hb]

/-- `CuspidalCubicRing p` is nontrivial. -/
scoped instance instNontrivial : Nontrivial (CuspidalCubicRing p) :=
  (toPolynomialRingHom p).domain_nontrivial

/-- `CuspidalCubicRing p` is an integral domain. -/
scoped instance instIsDomain : IsDomain (CuspidalCubicRing p) :=
  Function.Injective.isDomain (toPolynomialRingHom p) (toPolynomialRingHom_injective p)

/-- `CuspidalCubicRing p` has prime characteristic `p`. -/
scoped instance instCharP : CharP (CuspidalCubicRing p) p :=
  (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
    rw [← map_natCast (Ideal.Quotient.mk (cuspidalCubicRelIdeal p)) p,
      CharP.cast_eq_zero (MvPolynomial (Fin 2) (ZMod p)) p, map_zero]

private lemma coeff_one_paramAlgHom_eq_zero (P : MvPolynomial (Fin 2) (ZMod p)) :
    (paramAlgHom p P).coeff 1 = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [paramAlgHom]
  | add P₁ P₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X P i ih =>
    fin_cases i
    · rw [Fin.zero_eta, map_mul, show paramAlgHom p (MvPolynomial.X 0) = Polynomial.X ^ 2 by
        rw [paramAlgHom_def, MvPolynomial.aeval_X]; rfl, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [Finset.mem_antidiagonal] at huv
      rw [Polynomial.coeff_X_pow, ite_eq_right (by omega : uv.2 ≠ 2), mul_zero]
    · rw [Fin.mk_one, map_mul, show paramAlgHom p (MvPolynomial.X 1) = Polynomial.X ^ 3 by
        rw [paramAlgHom_def, MvPolynomial.aeval_X]; rfl, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [Finset.mem_antidiagonal] at huv
      rw [Polynomial.coeff_X_pow, ite_eq_right (by omega : uv.2 ≠ 3), mul_zero]

/-- For every prime `p`, `y ^ p` lies in `(span {x}).bracketPow p`. -/
theorem y_pow_mem_bracketPow_span_x : y p ^ p ∈ (Ideal.span {x p}).bracketPow p :=
  Ideal.pow_mem_bracketPow_span_of_sq_eq_cube (y_sq_eq_x_cube p) hp.out.two_le

/-- For every prime `p`, `y` does not belong to `Ideal.span {x}` in `CuspidalCubicRing p`. -/
theorem y_notMem_span_x : y p ∉ Ideal.span {x p} := by
  rw [Ideal.mem_span_singleton]; rintro ⟨z, hz⟩
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hpol := congrArg (toPolynomialRingHom p) hz
  rw [toPolynomialRingHom_y, map_mul, toPolynomialRingHom_x, toPolynomialRingHom_def] at hpol
  have hc3 := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff 3) hpol
  have h0 : (Polynomial.X ^ 2 * paramAlgHom p P).coeff 3 = (paramAlgHom p P).coeff 1 := by
    simpa only [mul_comm] using Polynomial.coeff_mul_X_pow (paramAlgHom p P) 2 1
  rw [show (Polynomial.X ^ 3 : Polynomial (ZMod p)).coeff 3 = 1 by simp, h0,
    coeff_one_paramAlgHom_eq_zero] at hc3
  exact one_ne_zero hc3

/-- **Separation witness (`IsDomain` vs `IsCyclicallyFPure`)** on `CuspidalCubicRing p`. -/
theorem not_isCyclicallyFPure : ¬ Ring.IsCyclicallyFPure (CuspidalCubicRing p) p := fun hcp ↦
  y_notMem_span_x p <|
    (@Ring.IsCyclicallyFPure.pow_mem_bracketPow_iff (CuspidalCubicRing p) _ p _ hcp
      (Ideal.span {x p}) (y p)).mp (y_pow_mem_bracketPow_span_x p)

/-- `CuspidalCubicRing p` is not `F`-pure at `p`. -/
theorem not_isFPure : ¬ Ring.IsFPure (CuspidalCubicRing p) p := fun hfp ↦
  not_isCyclicallyFPure p (@Ring.IsFPure.isCyclicallyFPure (CuspidalCubicRing p) _ p _ hfp)

/-- `CuspidalCubicRing p` is not Frobenius split at `p`. -/
theorem not_isFrobeniusSplit : ¬ Ring.IsFrobeniusSplit (CuspidalCubicRing p) p := fun hfs ↦
  not_isFPure p (@Ring.IsFrobeniusSplit.isFPure (CuspidalCubicRing p) _ p _ hfs)

end InstancesAndGenerators
end CuspidalCubicRing
