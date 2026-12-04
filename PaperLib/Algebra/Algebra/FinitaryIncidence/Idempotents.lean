module

public import PaperLib.Algebra.Algebra.FinitaryIncidence.Idealization
public import PaperLib.Algebra.Algebra.FinitaryIncidence.Units
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-!
# Centralizers, Primitive Idempotents, and Poset Reconstruction for Finitary Incidence Algebras

Let $(X, \le)$ and $(Y, \le)$ be arbitrary partially ordered sets. Following Khripchenko--Novikov,
Brusamarello--Fornaroli--Santulo, and Dugas--Wagner, this file establishes:

1. **Mutual centralizers and centers**: over a commutative semiring or commutative ring $R$, the
   elements of `IncidenceAlgebra R X` commuting with all of `FinitaryIncidenceAlgebra R X` are
   precisely the diagonal elements constant along `≤` (`commutes_all_finitary_iff`), which coincide
   with the center of `FinitaryIncidenceAlgebra R X` (`mem_subalgebra_center_iff`,
   `mem_center_iff`, `tfae_mem_center`) and determine the center of the Nagata idealization
   $D(X, R) = FI(X, R) \oplus I(X, R)$ (`mem_center_idealization_iff`). When $X$ is connected
   (`[Order.IsConnected X]`), $FI(X, R)$ is central over $R$ (`instIsCentral`) and
   $Z(D(X, R)) = \{(c_1 \cdot \delta, c_2 \cdot \delta)\}$
   (`mem_center_idealization_connected_iff`).
2. **Automatic augmentation preservation**: over any reduced commutative ring $R$ (`[CommRing R]
   [IsReduced R]`, including every field), every $R$-algebra isomorphism or anti-isomorphism between
   $D(X, R)$ and $D(Y, R)$ automatically preserves the square-zero augmentation ideals
   $\{0\} \oplus I(-, R)$ (`fst_map_inr_eq_zero`, `fst_unop_map_inr_eq_zero`), inducing canonical
   base (anti-)isomorphisms (`idealizationBaseAlgEquiv`, `idealizationBaseAntiAlgEquiv`).
3. **Idempotent diagonalization and poset reconstruction**: over any associative unital ring $R$,
   every idempotent $e \in FI(X, R)$ is conjugate via `idemConjUnit` to the diagonal idempotent
   `diag (fun x ↦ e x x)` (`inv_idemConjUnit_mul_mul_idemConjUnit`). Over a field $K$, the
   primitive idempotents (`TauCeti.IsPrimitiveIdempotent`) of $FI(X, K)$ and $D(X, K)$ are
   precisely the unit conjugates of the vertex idempotents `vertexIdem x` and `inl (vertexIdem x)`
   (`isPrimitiveIdempotent_iff`, `isPrimitiveIdempotent_idealization_iff`), inducing unique
   functorial poset isomorphisms and anti-isomorphisms (`inducedOrderIso`, `inducedAntiOrderIso`,
   `idealizationInducedOrderIso`, `idealizationInducedAntiOrderIso`) that carry algebra involutions
   to poset involutions.

## Main declarations

- Primitive idempotent transports: `TauCeti.IsPrimitiveIdempotent.op`,
  `TauCeti.IsPrimitiveIdempotent.of_op`, `TauCeti.IsPrimitiveIdempotent.unop_antiMap`,
  `TauCeti.IsPrimitiveIdempotent.conj`, `FinitaryIncidenceAlgebra.isPrimitiveIdempotent_op_iff`,
  `FinitaryIncidenceAlgebra.isPrimitiveIdempotent_unop_iff`,
  `FinitaryIncidenceAlgebra.isPrimitiveIdempotent_map_iff`,
  `FinitaryIncidenceAlgebra.isPrimitiveIdempotent_unop_antiMap_iff`,
  `FinitaryIncidenceAlgebra.isPrimitiveIdempotent_conj_iff`,
  `TrivSqZeroExt.isPrimitiveIdempotent_inl_iff`.
- Centralizers and centers: `FinitaryIncidenceAlgebra.commutes_all_finitary_iff`,
  `FinitaryIncidenceAlgebra.commutes_all_incidenceAlgebra_iff`,
  `FinitaryIncidenceAlgebra.mem_subalgebra_center_iff`,
  `FinitaryIncidenceAlgebra.mem_center_iff`, `FinitaryIncidenceAlgebra.tfae_mem_center`,
  `FinitaryIncidenceAlgebra.mem_center_idealization_iff`,
  `FinitaryIncidenceAlgebra.instIsCentral`,
  `FinitaryIncidenceAlgebra.mem_center_idealization_connected_iff`.
- Augmentation preservation: `FinitaryIncidenceAlgebra.fst_map_inr_eq_zero`,
  `FinitaryIncidenceAlgebra.fst_symm_map_inr_eq_zero`,
  `FinitaryIncidenceAlgebra.fst_unop_map_inr_eq_zero`,
  `FinitaryIncidenceAlgebra.fst_symm_op_inr_eq_zero`,
  `FinitaryIncidenceAlgebra.idealizationBaseAlgEquiv`,
  `FinitaryIncidenceAlgebra.idealizationBaseAntiAlgEquiv`.
- Idempotent conjugation and poset reconstruction:
  `FinitaryIncidenceAlgebra.idemConjElem`, `FinitaryIncidenceAlgebra.idemConjUnit`,
  `FinitaryIncidenceAlgebra.inv_idemConjUnit_mul_mul_idemConjUnit`,
  `FinitaryIncidenceAlgebra.isPrimitiveIdempotent_iff`,
  `FinitaryIncidenceAlgebra.conj_vertexIdem_eq_vertexIdem_iff`,
  `FinitaryIncidenceAlgebra.isPrimitiveIdempotent_idealization_iff`,
  `FinitaryIncidenceAlgebra.conj_inl_vertexIdem_eq_iff`,
  `FinitaryIncidenceAlgebra.inducedOrderIso`, `FinitaryIncidenceAlgebra.inducedAntiOrderIso`,
  `FinitaryIncidenceAlgebra.idealizationInducedOrderIso`,
  `FinitaryIncidenceAlgebra.idealizationInducedAntiOrderIso`.
-/

public section

open Function Set

namespace PaperLib

/-! ### 1. General Primitive Idempotent Transports and Idealization Lifting -/

namespace IsPrimitiveIdempotent

section Semiring
variable {A B : Type*} [Semiring A] [Semiring B]

/-- Primitivity of an idempotent is preserved on passing to `Aᵐᵒᵖ`. -/
theorem op {e : A} (he : TauCeti.IsPrimitiveIdempotent e) :
    TauCeti.IsPrimitiveIdempotent (MulOpposite.op e) where
  isIdempotentElem := MulOpposite.unop_injective (by simpa using he.isIdempotentElem.eq)
  ne_zero h := he.ne_zero (MulOpposite.op_injective h)
  eq_zero_or_eq_zero_of_add {e₁ e₂} h₁ h₂ h₁₂ h₂₁ hsum := by
    have hu₁ : IsIdempotentElem e₁.unop := by
      change e₁.unop * e₁.unop = e₁.unop; simpa using congrArg MulOpposite.unop h₁.eq
    have hu₂ : IsIdempotentElem e₂.unop := by
      change e₂.unop * e₂.unop = e₂.unop; simpa using congrArg MulOpposite.unop h₂.eq
    exact (he.eq_zero_or_eq_zero_of_add hu₁ hu₂ (by simpa using congrArg MulOpposite.unop h₂₁)
      (by simpa using congrArg MulOpposite.unop h₁₂)
      (by simpa using congrArg MulOpposite.unop hsum)).imp
      (fun h ↦ MulOpposite.unop_injective h) fun h ↦ MulOpposite.unop_injective h

/-- Primitivity of `MulOpposite.op e` in `Aᵐᵒᵖ` descends to `e` in `A`. -/
theorem of_op {e : A} (he : TauCeti.IsPrimitiveIdempotent (MulOpposite.op e)) :
    TauCeti.IsPrimitiveIdempotent e := by
  simpa using (op he).map (RingEquiv.opOp A).symm

/-- An anti-isomorphism `σ : A ≃+* Bᵐᵒᵖ` carries primitive idempotents of `A` to primitive
idempotents of `B`. -/
theorem unop_antiMap (σ : A ≃+* Bᵐᵒᵖ) {e : A} (he : TauCeti.IsPrimitiveIdempotent e) :
    TauCeti.IsPrimitiveIdempotent (σ e).unop :=
  of_op (MulOpposite.op_unop (σ e) ▸ he.map σ)

/-- Unit conjugation `e ↦ u * e * u⁻¹` preserves primitive idempotents in any semiring `A`. -/
theorem conj (u : Aˣ) {e : A} (he : TauCeti.IsPrimitiveIdempotent e) :
    TauCeti.IsPrimitiveIdempotent ((u : A) * e * (↑u⁻¹ : A)) := by
  simpa [AlgEquiv.conj_apply] using he.map (AlgEquiv.conj (K := ℕ) u).toRingEquiv

end Semiring
end IsPrimitiveIdempotent

namespace FinitaryIncidenceAlgebra

section PrimitiveTransports
variable {A B : Type*} [Semiring A] [Semiring B]

@[simp, grind =] theorem isPrimitiveIdempotent_op_iff {e : A} :
    TauCeti.IsPrimitiveIdempotent (MulOpposite.op e) ↔ TauCeti.IsPrimitiveIdempotent e :=
  ⟨IsPrimitiveIdempotent.of_op, IsPrimitiveIdempotent.op⟩

@[simp, grind =] theorem isPrimitiveIdempotent_unop_iff {e : Aᵐᵒᵖ} :
    TauCeti.IsPrimitiveIdempotent e.unop ↔ TauCeti.IsPrimitiveIdempotent e := by
  rw [← isPrimitiveIdempotent_op_iff, MulOpposite.op_unop]

@[simp] theorem isPrimitiveIdempotent_map_iff (σ : A ≃+* B) {e : A} :
    TauCeti.IsPrimitiveIdempotent (σ e) ↔ TauCeti.IsPrimitiveIdempotent e :=
  ⟨fun h ↦ by simpa using h.map σ.symm, fun h ↦ h.map σ⟩

/-- Primitivity of `(σ e).unop` under `σ : A ≃+* Bᵐᵒᵖ` is equivalent to primitivity of `e`. -/
theorem isPrimitiveIdempotent_unop_antiMap_iff (σ : A ≃+* Bᵐᵒᵖ) {e : A} :
    TauCeti.IsPrimitiveIdempotent (σ e).unop ↔ TauCeti.IsPrimitiveIdempotent e := by
  rw [isPrimitiveIdempotent_unop_iff, isPrimitiveIdempotent_map_iff]

@[simp] theorem isPrimitiveIdempotent_conj_iff (u : Aˣ) {e : A} :
    TauCeti.IsPrimitiveIdempotent ((u : A) * e * (↑u⁻¹ : A)) ↔ TauCeti.IsPrimitiveIdempotent e := by
  simpa [AlgEquiv.conj_apply] using
    isPrimitiveIdempotent_map_iff (AlgEquiv.conj (K := ℕ) u).toRingEquiv (e := e)

end PrimitiveTransports
end FinitaryIncidenceAlgebra

namespace TrivSqZeroExt
open _root_.TrivSqZeroExt

/-- In any trivial square-zero extension `TrivSqZeroExt R M`, `inl e` is a primitive idempotent if
and only if `e` is a primitive idempotent in `R`. -/
@[simp, grind =]
theorem isPrimitiveIdempotent_inl_iff {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] {e : R} :
    TauCeti.IsPrimitiveIdempotent (inl e : TrivSqZeroExt R M) ↔
      TauCeti.IsPrimitiveIdempotent e := by
  refine ⟨fun h ↦ h.of_map (inlAlgHom ℕ R M) inl_injective, fun he ↦ ?_⟩
  refine
    { isIdempotentElem := by change inl e * inl e = inl e; rw [← inl_mul, he.isIdempotentElem.eq]
      ne_zero := fun h ↦ he.ne_zero (congrArg fst h)
      eq_zero_or_eq_zero_of_add := fun {E₁ E₂} h₁ h₂ h₁₂ h₂₁ hsum ↦ ?_ }
  have hf₁ : IsIdempotentElem E₁.fst := by change E₁.fst * E₁.fst = E₁.fst; rw [← fst_mul, h₁.eq]
  have hf₂ : IsIdempotentElem E₂.fst := by change E₂.fst * E₂.fst = E₂.fst; rw [← fst_mul, h₂.eq]
  have hnil : ∀ {F : TrivSqZeroExt R M}, IsIdempotentElem F → F.fst = 0 → F = 0 :=
    fun {F} hF hF0 ↦ by
      have hF_eq : F = inr F.snd := ext (hF0.trans (fst_inr R _).symm) rfl
      rw [← hF.eq, hF_eq, inr_mul_inr]
  exact (he.eq_zero_or_eq_zero_of_add hf₁ hf₂
    (by simpa using congrArg fst h₁₂) (by simpa using congrArg fst h₂₁)
    (by simpa using congrArg fst hsum)).imp (hnil h₁) (hnil h₂)

end TrivSqZeroExt

namespace FinitaryIncidenceAlgebra

private theorem units_mul_conj {A : Type*} [Semiring A] (u v : Aˣ) (a : A) :
    (u : A) * ((v : A) * a * (↑v⁻¹ : A)) * (↑u⁻¹ : A) =
      (↑(u * v) : A) * a * (↑(u * v)⁻¹ : A) := by
  rw [Units.val_mul, mul_inv_rev, Units.val_mul]
  simp only [mul_assoc]

/-! ### 2. Mutual Centralizers and Centers
(`\label{prop:alg-fi-idem-centralizer-center}`(a)--(b)) -/

section OffDiagZero
variable {R X : Type*} [Zero R] [PartialOrder X]

/-- Every element of `IncidenceAlgebra R X` vanishing strictly off the diagonal lies in the image
of `diag`. -/
theorem eq_toIncidenceAlgebra_diag_of_offDiag_eq_zero {m : IncidenceAlgebra R X}
    (hm : ∀ x y : X, x ≠ y → m x y = 0) :
    m = (diag fun x ↦ m x x).toIncidenceAlgebra := by
  ext x y _; classical rw [toIncidenceAlgebra_apply, diag_apply]
  split_ifs with h
  · subst h; rfl
  · exact hm x y h

/-- Every element of `FinitaryIncidenceAlgebra R X` vanishing strictly off the diagonal equals
`diag (fun x ↦ f x x)`. -/
theorem eq_diag_of_offDiag_eq_zero {f : FinitaryIncidenceAlgebra R X}
    (hf : ∀ x y : X, x ≠ y → f x y = 0) :
    f = diag fun x ↦ f x x :=
  toIncidenceAlgebra_injective (eq_toIncidenceAlgebra_diag_of_offDiag_eq_zero hf)

end OffDiagZero

section CentralizerCommSemiring
variable {R X : Type*} [CommSemiring R] [PartialOrder X]

/-- An element `m : IncidenceAlgebra R X` commutes with every `f : FinitaryIncidenceAlgebra R X`
if and only if `m` is diagonal and constant along `≤`. -/
theorem commutes_all_finitary_iff {m : IncidenceAlgebra R X} :
    (∀ f : FinitaryIncidenceAlgebra R X, f • m = MulOpposite.op f • m) ↔
      (∀ x y : X, x ≠ y → m x y = 0) ∧ (∀ x y : X, x ≤ y → m x x = m y y) := by
  refine ⟨fun hm ↦ ⟨fun x y hne ↦ ?_, fun x y hxy ↦ ?_⟩, fun ⟨hoff, hconst⟩ f ↦ ?_⟩
  · have h := congrArg (fun n : IncidenceAlgebra R X ↦ n x y) (hm (vertexIdem x))
    rwa [vertexIdem_smul_apply_self, op_vertexIdem_smul_apply_of_ne hne.symm] at h
  · have h := congrArg (fun n : IncidenceAlgebra R X ↦ n x y) (hm (stdUnit x y))
    classical simpa [stdUnit_smul_apply hxy, op_stdUnit_smul_apply hxy] using h.symm
  · rw [eq_toIncidenceAlgebra_diag_of_offDiag_eq_zero hoff, ← toIncidenceAlgebra_mul_eq_smul,
      ← toIncidenceAlgebra_mul_eq_op_smul]
    refine congrArg toIncidenceAlgebra (ext fun x y _ ↦ ?_)
    rw [mul_diag_apply, diag_mul_apply]
    by_cases h0 : f x y = 0
    · simp [h0]
    · rw [hconst x y (f.le_of_ne_zero h0), mul_comm]

/-- Every element `m : IncidenceAlgebra R X` commuting with all of `FinitaryIncidenceAlgebra R X`
equals `(diag fun x ↦ m x x).toIncidenceAlgebra`. -/
theorem eq_toIncidenceAlgebra_diag_of_commutes_all_finitary {m : IncidenceAlgebra R X}
    (hm : ∀ f : FinitaryIncidenceAlgebra R X, f • m = MulOpposite.op f • m) :
    m = (diag fun x ↦ m x x).toIncidenceAlgebra :=
  eq_toIncidenceAlgebra_diag_of_offDiag_eq_zero (commutes_all_finitary_iff.mp hm).1

/-- An element `f : FinitaryIncidenceAlgebra R X` commutes with every `m : IncidenceAlgebra R X`
if and only if `f` is diagonal and constant along `≤`. -/
theorem commutes_all_incidenceAlgebra_iff {f : FinitaryIncidenceAlgebra R X} :
    (∀ m : IncidenceAlgebra R X, f • m = MulOpposite.op f • m) ↔
      (∀ x y : X, x ≠ y → f x y = 0) ∧ (∀ x y : X, x ≤ y → f x x = f y y) := by
  refine ⟨fun hf ↦ ⟨fun x y hne ↦ ?_, fun x y hxy ↦ ?_⟩, fun ⟨hoff, hconst⟩ m ↦ ?_⟩
  · have h := congrArg (fun n : IncidenceAlgebra R X ↦ n x y)
      (hf (vertexIdem y : FinitaryIncidenceAlgebra R X).toIncidenceAlgebra)
    rw [← toIncidenceAlgebra_mul_eq_smul, ← toIncidenceAlgebra_mul_eq_op_smul,
      toIncidenceAlgebra_apply, toIncidenceAlgebra_apply] at h
    classical
    rwa [mul_stdUnit_apply le_rfl, stdUnit_mul_apply le_rfl, ite_eq_left rfl,
      ite_eq_right hne] at h
  · have h := congrArg (fun n : IncidenceAlgebra R X ↦ n x y)
      (hf (stdUnit x y : FinitaryIncidenceAlgebra R X).toIncidenceAlgebra)
    rw [← toIncidenceAlgebra_mul_eq_smul, ← toIncidenceAlgebra_mul_eq_op_smul,
      toIncidenceAlgebra_apply, toIncidenceAlgebra_apply] at h
    classical simpa [mul_stdUnit_apply hxy, stdUnit_mul_apply hxy] using h
  · rw [eq_diag_of_offDiag_eq_zero hoff]
    refine IncidenceAlgebra.ext fun x y _ ↦ ?_
    rw [diag_smul_apply, op_diag_smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    by_cases h0 : m x y = 0
    · simp [h0]
    · rw [hconst x y (m.le_of_ne_zero h0), mul_comm]

/-- Membership criterion for `Subalgebra.center R (FinitaryIncidenceAlgebra R X)`: `f` is central
iff `f` is diagonal and `f x x = f y y` whenever `x ≤ y`. -/
theorem mem_subalgebra_center_iff {f : FinitaryIncidenceAlgebra R X} :
    f ∈ Subalgebra.center R (FinitaryIncidenceAlgebra R X) ↔
      (∀ x y : X, x ≠ y → f x y = 0) ∧ (∀ x y : X, x ≤ y → f x x = f y y) := by
  rw [Subalgebra.mem_center_iff]
  have hcomm : (∀ g : FinitaryIncidenceAlgebra R X, g * f = f * g) ↔
      ∀ g : FinitaryIncidenceAlgebra R X,
        g • f.toIncidenceAlgebra = MulOpposite.op g • f.toIncidenceAlgebra :=
    forall_congr' fun g ↦ by
      rw [← toIncidenceAlgebra_mul_eq_smul, ← toIncidenceAlgebra_mul_eq_op_smul,
        toIncidenceAlgebra_inj]
  rw [hcomm, commutes_all_finitary_iff]; rfl

/-- An element of `FinitaryIncidenceAlgebra R X` lies in `Subalgebra.center R _` iff it commutes
with the entire incidence space `IncidenceAlgebra R X`. -/
theorem mem_subalgebra_center_iff_commutes_all_incidenceAlgebra
    {f : FinitaryIncidenceAlgebra R X} :
    f ∈ Subalgebra.center R (FinitaryIncidenceAlgebra R X) ↔
      ∀ m : IncidenceAlgebra R X, f • m = MulOpposite.op f • m :=
  mem_subalgebra_center_iff.trans commutes_all_incidenceAlgebra_iff.symm

/-- Center of the Nagata idealization `D(X, R) = FI(X, R) ⊕ I(X, R)` as an `R`-subalgebra:
`(f, m)` is central iff `f` lies in `Z(FI(X, R))` and `m = g.toIncidenceAlgebra` for some
`g ∈ Z(FI(X, R))`. -/
theorem mem_center_idealization_iff
    {x : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)} :
    x ∈ Subalgebra.center R
        (TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)) ↔
      x.fst ∈ Subalgebra.center R (FinitaryIncidenceAlgebra R X) ∧
        ∃ g ∈ Subalgebra.center R (FinitaryIncidenceAlgebra R X),
          x.snd = g.toIncidenceAlgebra := by
  rw [TrivSqZeroExt.mem_subalgebra_center_iff]
  refine ⟨fun ⟨hfst, _, hR⟩ ↦ ⟨hfst, diag fun z ↦ x.snd z z, ?_,
      eq_toIncidenceAlgebra_diag_of_commutes_all_finitary hR⟩, ?_⟩
  · have h := commutes_all_finitary_iff.mp hR
    rw [mem_subalgebra_center_iff]
    exact ⟨fun a b hab ↦ diag_apply_of_ne _ hab, fun a b hab ↦ by simp [h.2 a b hab]⟩
  · rintro ⟨hfst, g, hg, hgsnd⟩
    refine ⟨hfst, mem_subalgebra_center_iff_commutes_all_incidenceAlgebra.mp hfst, fun s ↦ ?_⟩
    rw [hgsnd, ← toIncidenceAlgebra_mul_eq_smul, ← toIncidenceAlgebra_mul_eq_op_smul,
      Subalgebra.mem_center_iff.mp hg s]

end CentralizerCommSemiring

section CentralizerCommRing
variable {R X : Type*} [CommRing R] [PartialOrder X]

/-- Membership criterion for `Subring.center (FinitaryIncidenceAlgebra R X)`. -/
theorem mem_center_iff {f : FinitaryIncidenceAlgebra R X} :
    f ∈ Subring.center (FinitaryIncidenceAlgebra R X) ↔
      (∀ x y : X, x ≠ y → f x y = 0) ∧ (∀ x y : X, x ≤ y → f x x = f y y) := by
  rw [Subring.mem_center_iff, ← Subalgebra.mem_center_iff (R := R), mem_subalgebra_center_iff]

/-- **TFAE characterization of central elements of `FinitaryIncidenceAlgebra R X`**. -/
theorem tfae_mem_center (f : FinitaryIncidenceAlgebra R X) :
    List.TFAE
      [f ∈ Subring.center (FinitaryIncidenceAlgebra R X),
       f ∈ Subalgebra.center R (FinitaryIncidenceAlgebra R X),
       ∀ m : IncidenceAlgebra R X, f • m = MulOpposite.op f • m,
       (∀ x y : X, x ≠ y → f x y = 0) ∧ (∀ x y : X, x ≤ y → f x x = f y y)] := by
  tfae_have 1 ↔ 4 := mem_center_iff
  tfae_have 2 ↔ 4 := mem_subalgebra_center_iff
  tfae_have 3 ↔ 4 := commutes_all_incidenceAlgebra_iff
  tfae_finish

/-- `Subring.center` version of `mem_center_idealization_iff`. -/
theorem mem_subring_center_idealization_iff
    {x : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)} :
    x ∈ Subring.center (TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)) ↔
      x.fst ∈ Subring.center (FinitaryIncidenceAlgebra R X) ∧
        ∃ g ∈ Subring.center (FinitaryIncidenceAlgebra R X),
          x.snd = g.toIncidenceAlgebra := by
  simp only [Subring.mem_center_iff, ← Subalgebra.mem_center_iff (R := R),
    mem_center_idealization_iff]

end CentralizerCommRing

section ConnectedCenter

/-- On a connected poset `X`, an element of `FinitaryIncidenceAlgebra R X` lies in
`Subalgebra.center R _` if and only if it is an `R`-scalar multiple of `1`. -/
theorem mem_subalgebra_center_iff_exists_smul_one {R X : Type*} [CommSemiring R] [PartialOrder X]
    [Order.IsConnected X] {f : FinitaryIncidenceAlgebra R X} :
    f ∈ Subalgebra.center R (FinitaryIncidenceAlgebra R X) ↔ ∃ c : R, f = c • 1 := by
  constructor
  · intro hf
    obtain ⟨hoff, hconst⟩ := mem_subalgebra_center_iff.mp hf
    obtain ⟨x₀⟩ := Order.IsConnected.nonempty (X := X)
    refine ⟨f x₀ x₀, ?_⟩
    rw [eq_diag_of_offDiag_eq_zero hoff, one_def]
    ext x y _; classical
    by_cases hxy : x = y
    · subst hxy
      have hx : f x x = f x₀ x₀ :=
        Order.IsConnected.eq_of_le_imp_eq (fun _ _ hab ↦ hconst _ _ hab) x x₀
      simp [hx]
    · simp [diag_apply, hxy]
  · rintro ⟨c, rfl⟩
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Subalgebra.algebraMap_mem _ c

/-- When `X` is a connected poset, `Subalgebra.center R (FinitaryIncidenceAlgebra R X) = ⊥`. -/
theorem subalgebra_center_eq_bot (R X : Type*) [CommSemiring R] [PartialOrder X]
    [Order.IsConnected X] :
    Subalgebra.center R (FinitaryIncidenceAlgebra R X) = ⊥ := by
  ext f; rw [mem_subalgebra_center_iff_exists_smul_one, Algebra.mem_bot]
  simp [Algebra.algebraMap_eq_smul_one, eq_comm]

/-- When `X` is a connected poset, `FinitaryIncidenceAlgebra R X` is a central `R`-algebra. -/
instance instIsCentral (R X : Type*) [CommSemiring R] [PartialOrder X] [Order.IsConnected X] :
    Algebra.IsCentral R (FinitaryIncidenceAlgebra R X) where
  out := (subalgebra_center_eq_bot R X).le

/-- `Subring.center` specialization of `mem_subalgebra_center_iff_exists_smul_one` on a connected
poset. -/
theorem mem_center_iff_exists_smul_one {R X : Type*} [CommRing R] [PartialOrder X]
    [Order.IsConnected X] {f : FinitaryIncidenceAlgebra R X} :
    f ∈ Subring.center (FinitaryIncidenceAlgebra R X) ↔ ∃ c : R, f = c • 1 := by
  rw [Subring.mem_center_iff, ← Subalgebra.mem_center_iff (R := R),
    mem_subalgebra_center_iff_exists_smul_one]

/-- On a connected poset `X`, the center of `D(X, R) = FI(X, R) ⊕ I(X, R)` consists of all pairs
`inl (c₁ • 1) + inr (c₂ • delta R X)` for `c₁, c₂ : R`. -/
theorem mem_center_idealization_connected_iff {R X : Type*} [CommSemiring R] [PartialOrder X]
    [Order.IsConnected X]
    {x : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)} :
    x ∈ Subalgebra.center R
        (TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)) ↔
      ∃ c₁ c₂ : R,
        x = TrivSqZeroExt.inl (c₁ • (1 : FinitaryIncidenceAlgebra R X)) +
          TrivSqZeroExt.inr (c₂ • IncidenceAlgebra.delta R X) := by
  rw [mem_center_idealization_iff]
  constructor
  · rintro ⟨hfst, g, hg, hgsnd⟩
    obtain ⟨c₁, hc₁⟩ := mem_subalgebra_center_iff_exists_smul_one.mp hfst
    obtain ⟨c₂, rfl⟩ := mem_subalgebra_center_iff_exists_smul_one.mp hg
    refine ⟨c₁, c₂, ?_⟩
    conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x, hc₁, hgsnd, toIncidenceAlgebra_smul,
      toIncidenceAlgebra_one]
  · rintro ⟨c₁, c₂, rfl⟩
    refine ⟨?_, c₂ • 1, mem_subalgebra_center_iff_exists_smul_one.mpr ⟨c₂, rfl⟩, ?_⟩
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      exact mem_subalgebra_center_iff_exists_smul_one.mpr ⟨c₁, rfl⟩
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        toIncidenceAlgebra_smul, toIncidenceAlgebra_one]

/-- `Subring.center` version of `mem_center_idealization_connected_iff`. -/
theorem mem_subring_center_idealization_connected_iff {R X : Type*} [CommRing R] [PartialOrder X]
    [Order.IsConnected X]
    {x : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)} :
    x ∈ Subring.center (TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)) ↔
      ∃ c₁ c₂ : R,
        x = TrivSqZeroExt.inl (c₁ • (1 : FinitaryIncidenceAlgebra R X)) +
          TrivSqZeroExt.inr (c₂ • IncidenceAlgebra.delta R X) := by
  rw [Subring.mem_center_iff, ← Subalgebra.mem_center_iff (R := R),
    mem_center_idealization_connected_iff]

end ConnectedCenter

/-! ### 3. Automatic Augmentation Preservation (`\label{prop:alg-fi-idem-centralizer-center}`(c)) -/

section AugmentationPreservation

/-- The square-zero element `inr (delta R Y)` lies in the center of `D(Y, R)`. -/
theorem inr_delta_mem_subalgebra_center (R Y : Type*) [CommSemiring R] [PartialOrder Y] :
    (TrivSqZeroExt.inr (IncidenceAlgebra.delta R Y) :
      TrivSqZeroExt (FinitaryIncidenceAlgebra R Y) (IncidenceAlgebra R Y)) ∈
        Subalgebra.center R
          (TrivSqZeroExt (FinitaryIncidenceAlgebra R Y) (IncidenceAlgebra R Y)) := by
  rw [mem_center_idealization_iff]
  exact ⟨by rw [TrivSqZeroExt.fst_inr]; exact Subalgebra.zero_mem _,
    1, Subalgebra.one_mem _, by rw [TrivSqZeroExt.snd_inr, toIncidenceAlgebra_one]⟩

@[simp] theorem inr_delta_sq (R Y : Type*) [Semiring R] [PartialOrder Y] :
    (TrivSqZeroExt.inr (IncidenceAlgebra.delta R Y) :
      TrivSqZeroExt (FinitaryIncidenceAlgebra R Y) (IncidenceAlgebra R Y)) ^ 2 = 0 := by
  rw [sq, TrivSqZeroExt.inr_mul_inr]

private theorem fst_eq_zero_of_mem_center_of_mul_self_eq_zero {R X : Type*} [CommSemiring R]
    [IsReduced R] [PartialOrder X]
    {w : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)}
    (hcent : w ∈ Subalgebra.center R
      (TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)))
    (hsq : w * w = 0) : w.fst = 0 := by
  have hfst_cent : w.fst ∈ Subalgebra.center R (FinitaryIncidenceAlgebra R X) :=
    (mem_center_idealization_iff.mp hcent).1
  have hoff := (mem_subalgebra_center_iff.mp hfst_cent).1
  have hfst_sq : w.fst * w.fst = 0 := by simpa using congrArg TrivSqZeroExt.fst hsq
  rw [eq_diag_of_offDiag_eq_zero hoff]
  have hdiag : ∀ x : X, w.fst x x = 0 := fun x ↦
    IsReduced.eq_zero _ ⟨2, by rw [sq, ← mul_apply_self, hfst_sq, zero_apply]⟩
  ext x y _; classical simp [diag_apply, hdiag]

section ReducedCommSemiring
variable {R X Y : Type*} [CommSemiring R] [IsReduced R] [PartialOrder X] [PartialOrder Y]

/-- **Automatic augmentation preservation for isomorphisms**: over any reduced commutative
semiring (or reduced commutative ring / field) `R` and any partial orders `X, Y`, every `R`-algebra
isomorphism `Φ : D(X, R) ≃ₐ[R] D(Y, R)` maps `inr m` into `inr (I(Y, R))`. -/
theorem fst_map_inr_eq_zero
    (Φ : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X) ≃ₐ[R]
      TrivSqZeroExt (FinitaryIncidenceAlgebra R Y) (IncidenceAlgebra R Y))
    (m : IncidenceAlgebra R X) :
    (Φ (TrivSqZeroExt.inr m)).fst = 0 := by
  let zY : TrivSqZeroExt (FinitaryIncidenceAlgebra R Y) (IncidenceAlgebra R Y) :=
    TrivSqZeroExt.inr (IncidenceAlgebra.delta R Y)
  let w := Φ.symm zY
  have hw_cent : w ∈ Subalgebra.center R
      (TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)) := by
    rw [Subalgebra.mem_center_iff]; intro a; apply Φ.injective
    rw [map_mul, map_mul, Φ.apply_symm_apply]
    exact (Subalgebra.mem_center_iff.mp (inr_delta_mem_subalgebra_center R Y)) (Φ a)
  have hw_sq : w * w = 0 := by
    rw [← map_mul, show zY * zY = 0 by rw [← sq]; exact inr_delta_sq R Y, map_zero]
  have hwfst : w.fst = 0 := fst_eq_zero_of_mem_center_of_mul_self_eq_zero hw_cent hw_sq
  have hw_inr : w = TrivSqZeroExt.inr w.snd := by
    conv_lhs =>
      rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq w, hwfst, TrivSqZeroExt.inl_zero, zero_add]
  have hΦmul : Φ (TrivSqZeroExt.inr m) * zY = 0 := by
    have hmul0 : TrivSqZeroExt.inr m * w = 0 := by rw [hw_inr, TrivSqZeroExt.inr_mul_inr]
    have h := congrArg Φ hmul0
    rwa [map_mul, Φ.apply_symm_apply, map_zero] at h
  have hsnd : ((Φ (TrivSqZeroExt.inr m) * zY).snd) = 0 := by rw [hΦmul]; rfl
  simp only [zY, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
    MulOpposite.op_zero, zero_smul, add_zero, smul_delta] at hsnd
  exact toIncidenceAlgebra_injective hsnd

/-- Inverse augmentation preservation `(Φ.symm (inr n)).fst = 0` for any `R`-algebra isomorphism
`Φ : D(X, R) ≃ₐ[R] D(Y, R)` over a reduced commutative semiring `R`. -/
theorem fst_symm_map_inr_eq_zero
    (Φ : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X) ≃ₐ[R]
      TrivSqZeroExt (FinitaryIncidenceAlgebra R Y) (IncidenceAlgebra R Y))
    (n : IncidenceAlgebra R Y) :
    (Φ.symm (TrivSqZeroExt.inr n)).fst = 0 :=
  fst_map_inr_eq_zero Φ.symm n

/-- **Automatic augmentation preservation for anti-isomorphisms**: over any reduced commutative
semiring (or reduced commutative ring / field) `R` and any partial orders `X, Y`, every `R`-algebra
anti-isomorphism `Φ : D(X, R) ≃ₐ[R] D(Y, R)ᵐᵒᵖ` satisfies `(Φ (inr m)).unop.fst = 0`. -/
theorem fst_unop_map_inr_eq_zero
    (Φ : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X) ≃ₐ[R]
      (TrivSqZeroExt (FinitaryIncidenceAlgebra R Y) (IncidenceAlgebra R Y))ᵐᵒᵖ)
    (m : IncidenceAlgebra R X) :
    (Φ (TrivSqZeroExt.inr m)).unop.fst = 0 := by
  let zY : TrivSqZeroExt (FinitaryIncidenceAlgebra R Y) (IncidenceAlgebra R Y) :=
    TrivSqZeroExt.inr (IncidenceAlgebra.delta R Y)
  let w := Φ.symm (MulOpposite.op zY)
  have hΦw : (Φ w).unop = zY := by rw [Φ.apply_symm_apply, MulOpposite.unop_op]
  have hw_cent : w ∈ Subalgebra.center R
      (TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)) := by
    rw [Subalgebra.mem_center_iff]; intro a; apply Φ.injective; apply MulOpposite.unop_injective
    rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, hΦw]
    exact ((Subalgebra.mem_center_iff.mp (inr_delta_mem_subalgebra_center R Y)) (Φ a).unop).symm
  have hw_sq : w * w = 0 := by
    rw [← map_mul, ← MulOpposite.op_mul, show zY * zY = 0 by rw [← sq]; exact inr_delta_sq R Y,
      MulOpposite.op_zero, map_zero]
  have hwfst : w.fst = 0 := fst_eq_zero_of_mem_center_of_mul_self_eq_zero hw_cent hw_sq
  have hw_inr : w = TrivSqZeroExt.inr w.snd := by
    conv_lhs =>
      rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq w, hwfst, TrivSqZeroExt.inl_zero, zero_add]
  have hΦmul : (Φ (TrivSqZeroExt.inr m)).unop * zY = 0 := by
    have hmul0 : w * TrivSqZeroExt.inr m = 0 := by rw [hw_inr, TrivSqZeroExt.inr_mul_inr]
    have h := congrArg (fun u ↦ (Φ u).unop) hmul0
    rwa [map_mul, MulOpposite.unop_mul, hΦw, map_zero, MulOpposite.unop_zero] at h
  have hsnd : (((Φ (TrivSqZeroExt.inr m)).unop * zY).snd) = 0 := by rw [hΦmul]; rfl
  simp only [zY, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
    MulOpposite.op_zero, zero_smul, add_zero, smul_delta] at hsnd
  exact toIncidenceAlgebra_injective hsnd

/-- Inverse augmentation preservation `(Φ.symm (op (inr n))).fst = 0` for any `R`-algebra
anti-isomorphism `Φ : D(X, R) ≃ₐ[R] D(Y, R)ᵐᵒᵖ` over a reduced commutative semiring `R`. -/
theorem fst_symm_op_inr_eq_zero
    (Φ : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X) ≃ₐ[R]
      (TrivSqZeroExt (FinitaryIncidenceAlgebra R Y) (IncidenceAlgebra R Y))ᵐᵒᵖ)
    (n : IncidenceAlgebra R Y) :
    (Φ.symm (MulOpposite.op (TrivSqZeroExt.inr n))).fst = 0 := by
  have h := fst_unop_map_inr_eq_zero (AlgEquiv.antiSymm Φ) n
  rwa [AlgEquiv.antiSymm_apply, MulOpposite.unop_op] at h

end ReducedCommSemiring

section ReducedCommRingBase
variable {R X Y : Type*} [CommRing R] [IsReduced R] [PartialOrder X] [PartialOrder Y]

section IsoBase
variable (Ψ : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X) ≃ₐ[R]
  TrivSqZeroExt (FinitaryIncidenceAlgebra R Y) (IncidenceAlgebra R Y))

/-- Canonical base `R`-algebra isomorphism `FI(X, R) ≃ₐ[R] FI(Y, R)` induced modulo augmentation
ideals by any `R`-algebra isomorphism `Ψ : D(X, R) ≃ₐ[R] D(Y, R)` over a reduced commutative ring
`R`. -/
noncomputable def idealizationBaseAlgEquiv :
    FinitaryIncidenceAlgebra R X ≃ₐ[R] FinitaryIncidenceAlgebra R Y :=
  TrivSqZeroExt.fstAlgEquiv Ψ (fst_map_inr_eq_zero Ψ) (fst_symm_map_inr_eq_zero Ψ)

theorem idealizationBaseAlgEquiv_def :
    idealizationBaseAlgEquiv Ψ =
      TrivSqZeroExt.fstAlgEquiv Ψ (fst_map_inr_eq_zero Ψ) (fst_symm_map_inr_eq_zero Ψ) := (rfl)

@[simp, grind =] theorem idealizationBaseAlgEquiv_apply (f : FinitaryIncidenceAlgebra R X) :
    idealizationBaseAlgEquiv Ψ f = (Ψ (TrivSqZeroExt.inl f)).fst :=
  TrivSqZeroExt.fstAlgEquiv_apply Ψ (fst_map_inr_eq_zero Ψ) (fst_symm_map_inr_eq_zero Ψ) f

@[simp, grind =] theorem idealizationBaseAlgEquiv_symm :
    (idealizationBaseAlgEquiv Ψ).symm = idealizationBaseAlgEquiv Ψ.symm :=
  AlgEquiv.ext fun f ↦ (TrivSqZeroExt.fstAlgEquiv_symm_apply Ψ _ _ f).trans
    (idealizationBaseAlgEquiv_apply Ψ.symm f).symm

end IsoBase

section AntiBase
variable (Φ : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X) ≃ₐ[R]
  (TrivSqZeroExt (FinitaryIncidenceAlgebra R Y) (IncidenceAlgebra R Y))ᵐᵒᵖ)

/-- Canonical base `R`-algebra anti-isomorphism `FI(X, R) ≃ₐ[R] FI(Y, R)ᵐᵒᵖ` induced modulo
augmentation ideals by any `R`-algebra anti-isomorphism `Φ : D(X, R) ≃ₐ[R] D(Y, R)ᵐᵒᵖ` over a
reduced commutative ring `R`. -/
noncomputable def idealizationBaseAntiAlgEquiv :
    FinitaryIncidenceAlgebra R X ≃ₐ[R] (FinitaryIncidenceAlgebra R Y)ᵐᵒᵖ :=
  TrivSqZeroExt.fstAntiAlgEquiv Φ (fst_unop_map_inr_eq_zero Φ) (fst_symm_op_inr_eq_zero Φ)

theorem idealizationBaseAntiAlgEquiv_def :
    idealizationBaseAntiAlgEquiv Φ =
      TrivSqZeroExt.fstAntiAlgEquiv Φ (fst_unop_map_inr_eq_zero Φ) (fst_symm_op_inr_eq_zero Φ) :=
  (rfl)

@[simp, grind =] theorem unop_idealizationBaseAntiAlgEquiv_apply
    (f : FinitaryIncidenceAlgebra R X) :
    (idealizationBaseAntiAlgEquiv Φ f).unop = (Φ (TrivSqZeroExt.inl f)).unop.fst :=
  TrivSqZeroExt.unop_fstAntiAlgEquiv_apply Φ _ _ f

@[simp] theorem idealizationBaseAntiAlgEquiv_antiSymm :
    AlgEquiv.antiSymm (idealizationBaseAntiAlgEquiv Φ) =
      idealizationBaseAntiAlgEquiv (AlgEquiv.antiSymm Φ) :=
  AlgEquiv.ext fun g ↦ MulOpposite.unop_injective <| by
    rw [AlgEquiv.antiSymm_apply, MulOpposite.unop_op, unop_idealizationBaseAntiAlgEquiv_apply,
      AlgEquiv.antiSymm_apply, MulOpposite.unop_op]
    exact TrivSqZeroExt.fstAntiAlgEquiv_symm_op_apply Φ _ _ g

end AntiBase
end ReducedCommRingBase
end AugmentationPreservation

/-! ### 4. Idempotent Diagonalization and Poset Reconstruction
(`\label{thm:alg-fi-idem-poset}`) -/

section IdempotentDiagonalization
variable {R X : Type*} [Ring R] [PartialOrder X]

/-- Every diagonal entry `e x x` of an idempotent `e : FinitaryIncidenceAlgebra R X` is an
idempotent in `R`. -/
theorem isIdempotentElem_apply_self {e : FinitaryIncidenceAlgebra R X} (he : IsIdempotentElem e)
    (x : X) : IsIdempotentElem (e x x) := by
  change e x x * e x x = e x x; rw [← mul_apply_self, he.eq]

/-- If `e : FinitaryIncidenceAlgebra R X` is idempotent, then `diag (fun x ↦ e x x)` is idempotent.
-/
theorem isIdempotentElem_diag_apply_self {e : FinitaryIncidenceAlgebra R X}
    (he : IsIdempotentElem e) : IsIdempotentElem (diag fun x ↦ e x x) := by
  change diag (fun x ↦ e x x) * diag (fun x ↦ e x x) = diag fun x ↦ e x x
  rw [diag_mul]; ext x y _; classical
  by_cases h : x = y
  · subst h; simp [(isIdempotentElem_apply_self he x).eq]
  · simp [diag_apply, h]

/-- Canonical element `e * d + (1 - e) * (1 - d)` conjugating an idempotent
`e : FinitaryIncidenceAlgebra R X` to its diagonal part `d = diag (fun x ↦ e x x)`. -/
noncomputable def idemConjElem (e : FinitaryIncidenceAlgebra R X) :
    FinitaryIncidenceAlgebra R X :=
  e * diag (fun x ↦ e x x) + (1 - e) * (1 - diag (fun x ↦ e x x))

theorem idemConjElem_def (e : FinitaryIncidenceAlgebra R X) :
    idemConjElem e = e * diag (fun x ↦ e x x) + (1 - e) * (1 - diag (fun x ↦ e x x)) := (rfl)

/-- For any idempotent `e : FinitaryIncidenceAlgebra R X`, `idemConjElem e` has diagonal
identically equal to `1`. -/
@[simp, grind =] theorem idemConjElem_apply_self {e : FinitaryIncidenceAlgebra R X}
    (he : IsIdempotentElem e) (x : X) : idemConjElem e x x = 1 := by
  have hx : e x x * e x x = e x x := isIdempotentElem_apply_self he x
  simp only [idemConjElem_def, add_apply, mul_apply_self, sub_apply, one_apply_self,
    diag_apply_self]
  calc e x x * e x x + (1 - e x x) * (1 - e x x)
      = e x x + (1 * (1 - e x x) - e x x * (1 - e x x)) := by rw [hx, sub_mul]
    _ = e x x + ((1 - e x x) - (e x x - e x x * e x x)) := by rw [one_mul, mul_sub, mul_one]
    _ = 1 := by rw [hx, sub_self, sub_zero, add_sub_cancel]

/-- For any idempotent `e : FinitaryIncidenceAlgebra R X`, `idemConjElem e` is a two-sided unit. -/
theorem isUnit_idemConjElem {e : FinitaryIncidenceAlgebra R X} (he : IsIdempotentElem e) :
    IsUnit (idemConjElem e) :=
  isUnit_iff.mpr fun x ↦ by rw [idemConjElem_apply_self he]; exact isUnit_one

/-- Bundled unit `u ∈ U(FI(X, R))` with underlying element `idemConjElem e`, satisfying
`u⁻¹ * e * u = diag (fun x ↦ e x x)`. -/
noncomputable def idemConjUnit {e : FinitaryIncidenceAlgebra R X} (he : IsIdempotentElem e) :
    (FinitaryIncidenceAlgebra R X)ˣ :=
  (isUnit_idemConjElem he).unit

@[simp, grind =] theorem val_idemConjUnit {e : FinitaryIncidenceAlgebra R X}
    (he : IsIdempotentElem e) :
    (idemConjUnit he : FinitaryIncidenceAlgebra R X) = idemConjElem e :=
  IsUnit.unit_spec (isUnit_idemConjElem he)

/-- **Idempotent diagonalization in `FinitaryIncidenceAlgebra R X`**: over any associative unital
ring `R`, every idempotent `e` satisfies `(idemConjUnit he)⁻¹ * e * idemConjUnit he =
diag (fun x ↦ e x x)`. -/
theorem inv_idemConjUnit_mul_mul_idemConjUnit {e : FinitaryIncidenceAlgebra R X}
    (he : IsIdempotentElem e) :
    (↑(idemConjUnit he)⁻¹ : FinitaryIncidenceAlgebra R X) * e *
      (idemConjUnit he : FinitaryIncidenceAlgebra R X) = diag fun x ↦ e x x := by
  let d := diag fun x ↦ e x x
  have hd : d * d = d := isIdempotentElem_diag_apply_self he
  have he1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have hd1 : (1 - d) * d = 0 := by rw [sub_mul, one_mul, hd, sub_self]
  have h₁ : e * idemConjElem e = e * d := by
    calc e * (e * d + (1 - e) * (1 - d))
        = (e * e) * d + (e * (1 - e)) * (1 - d) := by rw [mul_add, ← mul_assoc, ← mul_assoc]
      _ = e * d := by rw [he.eq, he1, zero_mul, add_zero]
  have h₂ : idemConjElem e * d = e * d := by
    calc (e * d + (1 - e) * (1 - d)) * d
        = e * (d * d) + (1 - e) * ((1 - d) * d) := by rw [add_mul, mul_assoc, mul_assoc]
      _ = e * d := by rw [hd, hd1, mul_zero, add_zero]
  have hu : e * (idemConjUnit he : FinitaryIncidenceAlgebra R X) =
      (idemConjUnit he : FinitaryIncidenceAlgebra R X) * d := by rw [val_idemConjUnit, h₁, h₂]
  calc (↑(idemConjUnit he)⁻¹ : FinitaryIncidenceAlgebra R X) * e *
        (idemConjUnit he : FinitaryIncidenceAlgebra R X)
      = (↑(idemConjUnit he)⁻¹ : FinitaryIncidenceAlgebra R X) *
          ((idemConjUnit he : FinitaryIncidenceAlgebra R X) * d) := by rw [mul_assoc, hu]
    _ = d := by rw [← mul_assoc, Units.inv_mul, one_mul]

/-- Reverse conjugation form `idemConjUnit he * diag (fun x ↦ e x x) * (idemConjUnit he)⁻¹ = e`. -/
theorem idemConjUnit_mul_diag_mul_inv {e : FinitaryIncidenceAlgebra R X}
    (he : IsIdempotentElem e) :
    (idemConjUnit he : FinitaryIncidenceAlgebra R X) * (diag fun x ↦ e x x) *
      (↑(idemConjUnit he)⁻¹ : FinitaryIncidenceAlgebra R X) = e := by
  let u := idemConjUnit he
  rw [← inv_idemConjUnit_mul_mul_idemConjUnit he]
  calc (u : _) * ((↑u⁻¹ : _) * e * (u : _)) * (↑u⁻¹ : _)
      = ((u : _) * (↑u⁻¹ : _)) * e * ((u : _) * (↑u⁻¹ : _)) := by simp only [mul_assoc]
    _ = e := by rw [u.mul_inv, one_mul, mul_one]

/-- Over any ring `R`, an idempotent of `FinitaryIncidenceAlgebra R X` with identically zero
diagonal is `0`. -/
theorem eq_zero_of_isIdempotentElem_of_diag_eq_zero {e : FinitaryIncidenceAlgebra R X}
    (he : IsIdempotentElem e) (h0 : ∀ x : X, e x x = 0) : e = 0 := by
  rw [← idemConjUnit_mul_diag_mul_inv he, show (fun x ↦ e x x) = 0 from funext h0, diag_zero,
    mul_zero, zero_mul]

/-- Over any ring `R`, an idempotent of `FinitaryIncidenceAlgebra R X` with diagonal identically
`1` is `1`. -/
theorem eq_one_of_isIdempotentElem_of_diag_eq_one {e : FinitaryIncidenceAlgebra R X}
    (he : IsIdempotentElem e) (h1 : ∀ x : X, e x x = 1) : e = 1 := by
  rw [← idemConjUnit_mul_diag_mul_inv he, show (fun x ↦ e x x) = 1 from funext h1, diag_one,
    mul_one, Units.mul_inv]

end IdempotentDiagonalization

section VertexIdemConjugacyAndCorners
variable {R X : Type*} [Semiring R] [Nontrivial R] [PartialOrder X]

/-- If `u * vertexIdem x * u⁻¹ = vertexIdem y` in `FinitaryIncidenceAlgebra R X`, then `x = y`. -/
theorem eq_of_conj_vertexIdem_eq_vertexIdem {u : (FinitaryIncidenceAlgebra R X)ˣ} {x y : X}
    (h : (u : FinitaryIncidenceAlgebra R X) * vertexIdem x *
      (↑u⁻¹ : FinitaryIncidenceAlgebra R X) = vertexIdem y) : x = y := by
  by_contra hxy
  have hy := congrArg (fun f : FinitaryIncidenceAlgebra R X ↦ f y y) h
  rw [conj_units_apply_self, vertexIdem_apply_self,
    vertexIdem_apply_of_ne (fun hp ↦ hxy (congrArg Prod.fst hp).symm), mul_zero, zero_mul] at hy
  exact zero_ne_one hy

/-- If `u * vertexIdem x * u⁻¹ = v * vertexIdem y * v⁻¹` in `FinitaryIncidenceAlgebra R X`, then
`x = y`. -/
theorem eq_of_conj_vertexIdem_eq_conj_vertexIdem {u v : (FinitaryIncidenceAlgebra R X)ˣ} {x y : X}
    (h : (u : FinitaryIncidenceAlgebra R X) * vertexIdem x *
      (↑u⁻¹ : FinitaryIncidenceAlgebra R X) =
        (v : FinitaryIncidenceAlgebra R X) * vertexIdem y *
          (↑v⁻¹ : FinitaryIncidenceAlgebra R X)) : x = y := by
  refine eq_of_conj_vertexIdem_eq_vertexIdem (u := v⁻¹ * u) ?_
  rw [← units_mul_conj v⁻¹ u, inv_inv, h]
  calc (↑v⁻¹ : FinitaryIncidenceAlgebra R X) *
        ((v : FinitaryIncidenceAlgebra R X) * vertexIdem y *
          (↑v⁻¹ : FinitaryIncidenceAlgebra R X)) * (v : FinitaryIncidenceAlgebra R X)
      = ((↑v⁻¹ : FinitaryIncidenceAlgebra R X) * (v : FinitaryIncidenceAlgebra R X)) *
          vertexIdem y *
          ((↑v⁻¹ : FinitaryIncidenceAlgebra R X) * (v : FinitaryIncidenceAlgebra R X)) := by
        simp only [mul_assoc]
    _ = vertexIdem y := by rw [v.inv_mul, one_mul, mul_one]

/-- Two vertex idempotents `vertexIdem x` and `vertexIdem y` are unit-conjugate in
`FinitaryIncidenceAlgebra R X` if and only if `x = y`. -/
@[simp] theorem conj_vertexIdem_eq_vertexIdem_iff {x y : X} :
    (∃ u : (FinitaryIncidenceAlgebra R X)ˣ,
      (u : FinitaryIncidenceAlgebra R X) * vertexIdem x *
        (↑u⁻¹ : FinitaryIncidenceAlgebra R X) = vertexIdem y) ↔ x = y :=
  ⟨fun ⟨_, hu⟩ ↦ eq_of_conj_vertexIdem_eq_vertexIdem hu,
   fun h ↦ ⟨1, by subst h; rw [Units.val_one, inv_one, Units.val_one, one_mul, mul_one]⟩⟩

/-- If `U * inl (vertexIdem x) * U⁻¹ = inl (vertexIdem y)` in `D(X, R)`, then `x = y`. -/
theorem eq_of_conj_inl_vertexIdem_eq
    {U : (TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X))ˣ} {x y : X}
    (h : (U : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)) *
      TrivSqZeroExt.inl (vertexIdem x) *
      (↑U⁻¹ : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)) =
        TrivSqZeroExt.inl (vertexIdem y)) : x = y := by
  have hfst := congrArg TrivSqZeroExt.fst h
  rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.fst_inl] at hfst
  let u : (FinitaryIncidenceAlgebra R X)ˣ :=
    Units.map
      (TrivSqZeroExt.fstHom ℕ (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)).toMonoidHom U
  exact eq_of_conj_vertexIdem_eq_vertexIdem (u := u) hfst

/-- Two vertex idempotents `inl (vertexIdem x)` and `inl (vertexIdem y)` are unit-conjugate in
`D(X, R)` if and only if `x = y`. -/
@[simp] theorem conj_inl_vertexIdem_eq_iff {x y : X} :
    (∃ U : (TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X))ˣ,
      (U : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)) *
        TrivSqZeroExt.inl (vertexIdem x) *
        (↑U⁻¹ : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)) =
          TrivSqZeroExt.inl (vertexIdem y)) ↔ x = y :=
  ⟨fun ⟨_, hU⟩ ↦ eq_of_conj_inl_vertexIdem_eq hU,
   fun h ↦ ⟨1, by subst h; rw [Units.val_one, inv_one, Units.val_one, one_mul, mul_one]⟩⟩

/-- Corner characterization of the partial order `≤` inside `FinitaryIncidenceAlgebra R X`:
`vertexIdem x * FI(X, R) * vertexIdem x' ≠ {0}` if and only if `x ≤ x'`. -/
theorem exists_vertexIdem_mul_mul_vertexIdem_ne_zero_iff {x x' : X} :
    (∃ f : FinitaryIncidenceAlgebra R X,
      (vertexIdem x : FinitaryIncidenceAlgebra R X) * f * vertexIdem x' ≠ 0) ↔ x ≤ x' := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hxx' ↦ ⟨stdUnit x x', ?_⟩⟩
  · by_contra hnot
    exact hf (by rw [vertexIdem_mul_mul_vertexIdem, stdUnit_eq_zero_of_not_le hnot, smul_zero])
  · rw [stdUnit_mul_stdUnit_same le_rfl hxx', stdUnit_mul_stdUnit_same hxx' le_rfl]
    intro h0
    have hval : (1 : R) = 0 := by
      simpa [hxx'] using congrArg (fun g : FinitaryIncidenceAlgebra R X ↦ g x x') h0
    exact one_ne_zero hval

end VertexIdemConjugacyAndCorners

private theorem exists_conj_mul_mul_conj_ne_zero_iff {A : Type*} [Semiring A] (u₁ u₂ : Aˣ)
    (e₁ e₂ : A) :
    (∃ b : A, ((u₁ : A) * e₁ * (↑u₁⁻¹ : A)) * b * ((u₂ : A) * e₂ * (↑u₂⁻¹ : A)) ≠ 0) ↔
      ∃ a : A, e₁ * a * e₂ ≠ 0 := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨(↑u₁⁻¹ : A) * b * (u₂ : A), fun h0 ↦ hb ?_⟩
    calc ((u₁ : A) * e₁ * (↑u₁⁻¹ : A)) * b * ((u₂ : A) * e₂ * (↑u₂⁻¹ : A))
        = (u₁ : A) * (e₁ * ((↑u₁⁻¹ : A) * b * (u₂ : A)) * e₂) * (↑u₂⁻¹ : A) := by
          simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  · rintro ⟨a, ha⟩
    refine ⟨(u₁ : A) * a * (↑u₂⁻¹ : A), fun h0 ↦ ha ?_⟩
    have hmid : (u₁ : A) * (e₁ * a * e₂) * (↑u₂⁻¹ : A) = 0 := by
      calc (u₁ : A) * (e₁ * a * e₂) * (↑u₂⁻¹ : A)
          = ((u₁ : A) * e₁ * (↑u₁⁻¹ : A)) * ((u₁ : A) * a * (↑u₂⁻¹ : A)) *
              ((u₂ : A) * e₂ * (↑u₂⁻¹ : A)) := by
            simp only [mul_assoc, u₁.inv_mul_cancel_left, u₂.inv_mul_cancel_left]
        _ = 0 := h0
    calc e₁ * a * e₂
        = (↑u₁⁻¹ : A) * ((u₁ : A) * (e₁ * a * e₂) * (↑u₂⁻¹ : A)) * (u₂ : A) := by
          simp only [mul_assoc, u₁.inv_mul_cancel_left, u₂.inv_mul, mul_one]
      _ = 0 := by rw [hmid, mul_zero, zero_mul]

private def antiMapUnit {K A B : Type*} [CommSemiring K] [Semiring A] [Semiring B]
    [Algebra K A] [Algebra K B] (ρ : A ≃ₐ[K] Bᵐᵒᵖ) (u : Aˣ) : Bˣ where
  val := (ρ (↑u⁻¹ : A)).unop
  inv := (ρ (u : A)).unop
  val_inv := by rw [← MulOpposite.unop_mul, ← map_mul, u.mul_inv, map_one, MulOpposite.unop_one]
  inv_val := by rw [← MulOpposite.unop_mul, ← map_mul, u.inv_mul, map_one, MulOpposite.unop_one]

private theorem unop_antiMap_conj {K A B : Type*} [CommSemiring K] [Semiring A] [Semiring B]
    [Algebra K A] [Algebra K B] (ρ : A ≃ₐ[K] Bᵐᵒᵖ) (u : Aˣ) (a : A) :
    (ρ ((u : A) * a * (↑u⁻¹ : A))).unop =
      (antiMapUnit ρ u : B) * (ρ a).unop * (↑(antiMapUnit ρ u)⁻¹ : B) := by
  rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, mul_assoc]; rfl

section PrimitiveIdempotentsField
variable {K X Y Z : Type*} [Field K] [PartialOrder X] [PartialOrder Y] [PartialOrder Z]

/-- Over a field `K`, every vertex idempotent `vertexIdem x` in `FinitaryIncidenceAlgebra K X` is
a primitive idempotent. -/
theorem isPrimitiveIdempotent_vertexIdem (x : X) :
    TauCeti.IsPrimitiveIdempotent (vertexIdem x : FinitaryIncidenceAlgebra K X) where
  isIdempotentElem := isIdempotentElem_vertexIdem x
  ne_zero h := one_ne_zero (α := K)
    (by simpa using congrArg (fun f : FinitaryIncidenceAlgebra K X ↦ f x x) h)
  eq_zero_or_eq_zero_of_add {f g} hf hg hfg _ hsum := by
    have hzero : ∀ {a b : FinitaryIncidenceAlgebra K X} {z : X},
        IsIdempotentElem a → a * b = 0 → a z z + b z z = 0 → a z z = 0 :=
      fun {a b z} ha hab hzb ↦ by
        have hmul : a z z * b z z = 0 := by
          simpa using congrArg (fun p : FinitaryIncidenceAlgebra K X ↦ p z z) hab
        calc a z z = a z z * a z z + a z z * b z z := by
              rw [(isIdempotentElem_apply_self ha z).eq, hmul, add_zero]
          _ = a z z * (a z z + b z z) := (mul_add _ _ _).symm
          _ = 0 := by rw [hzb, mul_zero]
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp (isIdempotentElem_apply_self hf x) with h0 | h1
    · refine Or.inl (eq_zero_of_isIdempotentElem_of_diag_eq_zero hf fun z ↦ ?_)
      by_cases hzx : z = x
      · exact hzx ▸ h0
      · exact hzero hf hfg (by
          simpa [vertexIdem_apply_of_ne (fun hp ↦ hzx (congrArg Prod.fst hp))] using
            congrArg (fun p : FinitaryIncidenceAlgebra K X ↦ p z z) hsum)
    · refine Or.inr (eq_zero_of_isIdempotentElem_of_diag_eq_zero hg fun z ↦ ?_)
      by_cases hzx : z = x
      · subst hzx
        have hxsum : f z z + g z z = 1 := by
          simpa [vertexIdem_apply_self] using
            congrArg (fun p : FinitaryIncidenceAlgebra K X ↦ p z z) hsum
        rw [h1] at hxsum; exact add_left_cancel (hxsum.trans (add_zero 1).symm)
      · have hzsum : g z z + f z z = 0 := by
          rw [add_comm]
          simpa [vertexIdem_apply_of_ne (fun hp ↦ hzx (congrArg Prod.fst hp))] using
            congrArg (fun p : FinitaryIncidenceAlgebra K X ↦ p z z) hsum
        have hgf' : g z z * f z z = 0 := by
          rw [mul_comm]
          simpa using congrArg (fun p : FinitaryIncidenceAlgebra K X ↦ p z z) hfg
        calc g z z = g z z * g z z + g z z * f z z := by
              rw [(isIdempotentElem_apply_self hg z).eq, hgf', add_zero]
          _ = g z z * (g z z + f z z) := (mul_add _ _ _).symm
          _ = 0 := by rw [hzsum, mul_zero]

/-- **Classification of primitive idempotents in `FinitaryIncidenceAlgebra K X` over a field**:
`e` is a primitive idempotent if and only if `e = u * vertexIdem x * u⁻¹` for some `x : X` and
`u : (FinitaryIncidenceAlgebra K X)ˣ`. -/
theorem isPrimitiveIdempotent_iff {e : FinitaryIncidenceAlgebra K X} :
    TauCeti.IsPrimitiveIdempotent e ↔
      ∃ (x : X) (u : (FinitaryIncidenceAlgebra K X)ˣ),
        e = (u : FinitaryIncidenceAlgebra K X) * vertexIdem x *
          (↑u⁻¹ : FinitaryIncidenceAlgebra K X) := by
  constructor
  · intro he
    let u := idemConjUnit he.isIdempotentElem
    let d := diag fun z ↦ e z z
    have hd_prim : TauCeti.IsPrimitiveIdempotent d := by
      change TauCeti.IsPrimitiveIdempotent (diag fun z ↦ e z z)
      rw [← inv_idemConjUnit_mul_mul_idemConjUnit he.isIdempotentElem]
      exact IsPrimitiveIdempotent.conj u⁻¹ he
    have hex : ∃ x : X, e x x ≠ 0 := by
      by_contra! hall
      exact hd_prim.ne_zero (by rw [show d = diag 0 from congrArg diag (funext hall), diag_zero])
    obtain ⟨x, hxne⟩ := hex
    have hx1 : e x x = 1 :=
      (IsIdempotentElem.iff_eq_zero_or_one.mp
        (isIdempotentElem_apply_self he.isIdempotentElem x)).resolve_left hxne
    have hdx : d * vertexIdem x = vertexIdem x := by
      ext a b _; classical rw [diag_mul_apply, stdUnit_apply]
      split_ifs with h
      · rw [h.2.1, hx1, mul_one]
      · rw [mul_zero]
    have hxd : vertexIdem x * d = vertexIdem x := by
      ext a b _; classical rw [mul_diag_apply, stdUnit_apply]
      split_ifs with h
      · rw [h.2.2, hx1, one_mul]
      · rw [zero_mul]
    have hv_eq : vertexIdem x = d :=
      (hd_prim.eq_zero_or_eq (isIdempotentElem_vertexIdem x) hdx hxd).resolve_left
        (isPrimitiveIdempotent_vertexIdem x).ne_zero
    exact ⟨x, u, by rw [hv_eq]; exact (idemConjUnit_mul_diag_mul_inv he.isIdempotentElem).symm⟩
  · rintro ⟨x, u, rfl⟩
    exact IsPrimitiveIdempotent.conj u (isPrimitiveIdempotent_vertexIdem x)

/-- Every primitive idempotent of `FinitaryIncidenceAlgebra K X` is conjugate to `vertexIdem x`
for a *unique* vertex `x : X`. -/
theorem existsUnique_vertexIdem_conj_of_isPrimitiveIdempotent {e : FinitaryIncidenceAlgebra K X}
    (he : TauCeti.IsPrimitiveIdempotent e) :
    ∃! x : X, ∃ u : (FinitaryIncidenceAlgebra K X)ˣ,
      e = (u : FinitaryIncidenceAlgebra K X) * vertexIdem x *
        (↑u⁻¹ : FinitaryIncidenceAlgebra K X) := by
  obtain ⟨x, u, hxu⟩ := isPrimitiveIdempotent_iff.mp he
  exact ⟨x, ⟨u, hxu⟩, fun y ⟨v, hyv⟩ ↦
    eq_of_conj_vertexIdem_eq_conj_vertexIdem (hyv.symm.trans hxu)⟩

/-- **Classification of primitive idempotents in `D(X, K) = FI(X, K) ⊕ I(X, K)` over a field**:
`E` is a primitive idempotent in `D(X, K)` if and only if `E = U * inl (vertexIdem x) * U⁻¹` for
some `x : X` and `U : D(X, K)ˣ`. -/
theorem isPrimitiveIdempotent_idealization_iff
    {E : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)} :
    TauCeti.IsPrimitiveIdempotent E ↔
      ∃ (x : X) (U : (TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X))ˣ),
        E = (U : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)) *
          TrivSqZeroExt.inl (vertexIdem x) *
          (↑U⁻¹ : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)) := by
  let D := TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)
  constructor
  · intro hE
    let P : Dˣ := TrivSqZeroExt.peirceConjUnit E hE.isIdempotentElem
    have hPE := TrivSqZeroExt.peirceConjUnit_mul_inl_fst_mul_inv E hE.isIdempotentElem
    have hinl_prim : TauCeti.IsPrimitiveIdempotent (TrivSqZeroExt.inl E.fst : D) := by
      have hconj : (↑P⁻¹ : D) * E * (P : D) = TrivSqZeroExt.inl E.fst := by
        conv_lhs => rw [← hPE]
        change (↑P⁻¹ : D) * ((P : D) * TrivSqZeroExt.inl E.fst * (↑P⁻¹ : D)) *
          (↑(P⁻¹)⁻¹ : D) = _
        rw [units_mul_conj P⁻¹ P, inv_mul_cancel, Units.val_one, inv_one,
          Units.val_one, one_mul, mul_one]
      rw [← hconj]; exact IsPrimitiveIdempotent.conj P⁻¹ hE
    obtain ⟨x, u, hu⟩ := isPrimitiveIdempotent_iff.mp
      (TrivSqZeroExt.isPrimitiveIdempotent_inl_iff.mp hinl_prim)
    let V : Dˣ := Units.map (TrivSqZeroExt.inlAlgHom K _ _).toMonoidHom u
    have hV : (TrivSqZeroExt.inl E.fst : D) =
        (V : D) * TrivSqZeroExt.inl (vertexIdem x) * (↑V⁻¹ : D) := by
      rw [hu, TrivSqZeroExt.inl_mul, TrivSqZeroExt.inl_mul]; rfl
    exact ⟨x, P * V, by rw [← hPE, hV, units_mul_conj]⟩
  · rintro ⟨x, U, rfl⟩
    exact IsPrimitiveIdempotent.conj U
      (TrivSqZeroExt.isPrimitiveIdempotent_inl_iff.mpr (isPrimitiveIdempotent_vertexIdem x))

/-! ### 5. Poset Reconstruction from Algebra Isomorphisms and Anti-Isomorphisms -/

private noncomputable def inducedFun
    (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y) (x : X) : Y :=
  (isPrimitiveIdempotent_iff.mp ((isPrimitiveIdempotent_vertexIdem x).map η.toRingEquiv)).choose

private theorem inducedFun_spec
    (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y) (x : X) :
    ∃ u : (FinitaryIncidenceAlgebra K Y)ˣ,
      η (vertexIdem x) =
        (u : FinitaryIncidenceAlgebra K Y) * vertexIdem (inducedFun η x) *
          (↑u⁻¹ : FinitaryIncidenceAlgebra K Y) :=
  (isPrimitiveIdempotent_iff.mp
    ((isPrimitiveIdempotent_vertexIdem x).map η.toRingEquiv)).choose_spec

private theorem inducedFun_left_inv {A B : Type*} [PartialOrder A] [PartialOrder B]
    (η : FinitaryIncidenceAlgebra K A ≃ₐ[K] FinitaryIncidenceAlgebra K B) (a : A) :
    inducedFun η.symm (inducedFun η a) = a := by
  obtain ⟨u, hu⟩ := inducedFun_spec η a
  obtain ⟨v, hv⟩ := inducedFun_spec η.symm (inducedFun η a)
  let u' : (FinitaryIncidenceAlgebra K A)ˣ := Units.map η.symm.toAlgHom.toMonoidHom u
  refine eq_of_conj_vertexIdem_eq_vertexIdem (u := u' * v) ?_
  rw [← units_mul_conj, ← hv]
  change η.symm (u : _) * η.symm (vertexIdem (inducedFun η a)) * η.symm (↑u⁻¹ : _) = vertexIdem a
  rw [← map_mul, ← map_mul, ← hu, η.symm_apply_apply]

/-- Canonical poset isomorphism $\alpha_\eta : X \simeq_o Y$ reconstructed from a $K$-algebra
isomorphism $\eta : FI(X, K) \simeq_K FI(Y, K)$ over a field $K$. -/
noncomputable def inducedOrderIso
    (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y) : X ≃o Y where
  toFun := inducedFun η
  invFun := inducedFun η.symm
  left_inv := inducedFun_left_inv η
  right_inv y := by
    have hss : η.symm.symm = η := AlgEquiv.ext fun _ ↦ rfl
    exact hss ▸ inducedFun_left_inv η.symm y
  map_rel_iff' := @fun x₁ x₂ ↦ by
    change inducedFun η x₁ ≤ inducedFun η x₂ ↔ x₁ ≤ x₂
    obtain ⟨u₁, hu₁⟩ := inducedFun_spec η x₁
    obtain ⟨u₂, hu₂⟩ := inducedFun_spec η x₂
    rw [← exists_vertexIdem_mul_mul_vertexIdem_ne_zero_iff (R := K),
      ← exists_vertexIdem_mul_mul_vertexIdem_ne_zero_iff (R := K),
      ← exists_conj_mul_mul_conj_ne_zero_iff u₁ u₂, ← hu₁, ← hu₂]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨η.symm g, fun h0 ↦ hg (by
        have hmap := congrArg η h0
        rwa [map_mul, map_mul, η.apply_symm_apply, map_zero] at hmap)⟩,
      fun ⟨f, hf⟩ ↦ ⟨η f, fun h0 ↦ hf (η.injective (by
        rw [map_mul, map_mul, h0, map_zero]))⟩⟩

/-- Conjugacy specification for `inducedOrderIso`: `η (vertexIdem x)` is unit-conjugate to
`vertexIdem (inducedOrderIso η x)`. -/
theorem exists_unit_map_vertexIdem_eq
    (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y) (x : X) :
    ∃ u : (FinitaryIncidenceAlgebra K Y)ˣ,
      η (vertexIdem x) =
        (u : FinitaryIncidenceAlgebra K Y) * vertexIdem (inducedOrderIso η x) *
          (↑u⁻¹ : FinitaryIncidenceAlgebra K Y) :=
  inducedFun_spec η x

/-- Uniqueness characterization of `inducedOrderIso`: if `η (vertexIdem x) = u * vertexIdem y * u⁻¹`
then `y = inducedOrderIso η x`. -/
theorem eq_inducedOrderIso_of_conj
    (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y) {x : X} {y : Y}
    (h : ∃ u : (FinitaryIncidenceAlgebra K Y)ˣ,
      η (vertexIdem x) =
        (u : FinitaryIncidenceAlgebra K Y) * vertexIdem y *
          (↑u⁻¹ : FinitaryIncidenceAlgebra K Y)) :
    y = inducedOrderIso η x := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := exists_unit_map_vertexIdem_eq η x
  exact eq_of_conj_vertexIdem_eq_conj_vertexIdem (hu.symm.trans hv)

private noncomputable def inducedAntiFun
    (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ) (x : X) : Y :=
  (isPrimitiveIdempotent_iff.mp
    (IsPrimitiveIdempotent.unop_antiMap ρ.toRingEquiv (isPrimitiveIdempotent_vertexIdem x))).choose

private theorem inducedAntiFun_spec
    (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ) (x : X) :
    ∃ u : (FinitaryIncidenceAlgebra K Y)ˣ,
      (ρ (vertexIdem x)).unop =
        (u : FinitaryIncidenceAlgebra K Y) * vertexIdem (inducedAntiFun ρ x) *
          (↑u⁻¹ : FinitaryIncidenceAlgebra K Y) :=
  (isPrimitiveIdempotent_iff.mp (IsPrimitiveIdempotent.unop_antiMap ρ.toRingEquiv
    (isPrimitiveIdempotent_vertexIdem x))).choose_spec

private theorem inducedAntiFun_left_inv {A B : Type*} [PartialOrder A] [PartialOrder B]
    (ρ : FinitaryIncidenceAlgebra K A ≃ₐ[K] (FinitaryIncidenceAlgebra K B)ᵐᵒᵖ) (a : A) :
    inducedAntiFun (AlgEquiv.antiSymm ρ) (inducedAntiFun ρ a) = a := by
  obtain ⟨u, hu⟩ := inducedAntiFun_spec ρ a
  obtain ⟨v, hv⟩ := inducedAntiFun_spec (AlgEquiv.antiSymm ρ) (inducedAntiFun ρ a)
  let w := antiMapUnit (AlgEquiv.antiSymm ρ) u
  refine eq_of_conj_vertexIdem_eq_vertexIdem (u := w * v) ?_
  rw [← units_mul_conj, ← hv, ← unop_antiMap_conj, ← hu, AlgEquiv.antiSymm_apply,
    MulOpposite.unop_op, MulOpposite.op_unop, ρ.symm_apply_apply]

/-- Canonical poset anti-isomorphism $\lambda_\rho : X \simeq_o Y^{\mathrm{op}}$ reconstructed from
a $K$-algebra anti-isomorphism $\rho : FI(X, K) \simeq_K FI(Y, K)^{\mathrm{op}}$ over a field $K$.
-/
noncomputable def inducedAntiOrderIso
    (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ) : X ≃o Yᵒᵈ where
  toFun x := OrderDual.toDual (inducedAntiFun ρ x)
  invFun y := inducedAntiFun (AlgEquiv.antiSymm ρ) (OrderDual.ofDual y)
  left_inv := inducedAntiFun_left_inv ρ
  right_inv y := by
    have hss : AlgEquiv.antiSymm (AlgEquiv.antiSymm ρ) = ρ :=
      AlgEquiv.ext fun x ↦ MulOpposite.unop_injective <| by
      rw [AlgEquiv.antiSymm_apply, MulOpposite.unop_op, AlgEquiv.antiSymm_symm_apply,
        MulOpposite.unop_op]
    have h := inducedAntiFun_left_inv (AlgEquiv.antiSymm ρ) (OrderDual.ofDual y)
    rw [hss] at h
    exact OrderDual.ofDual.injective h
  map_rel_iff' := @fun x₁ x₂ ↦ by
    change inducedAntiFun ρ x₂ ≤ inducedAntiFun ρ x₁ ↔ x₁ ≤ x₂
    obtain ⟨u₁, hu₁⟩ := inducedAntiFun_spec ρ x₁
    obtain ⟨u₂, hu₂⟩ := inducedAntiFun_spec ρ x₂
    rw [← exists_vertexIdem_mul_mul_vertexIdem_ne_zero_iff (R := K),
      ← exists_vertexIdem_mul_mul_vertexIdem_ne_zero_iff (R := K),
      ← exists_conj_mul_mul_conj_ne_zero_iff u₂ u₁, ← hu₂, ← hu₁]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨ρ.symm (MulOpposite.op g), fun h0 ↦ hg ?_⟩
      have hmap := congrArg (fun a ↦ (ρ a).unop) h0
      rwa [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, ρ.apply_symm_apply,
        MulOpposite.unop_op, map_zero, MulOpposite.unop_zero, ← mul_assoc] at hmap
    · rintro ⟨f, hf⟩
      refine ⟨(ρ f).unop, fun h0 ↦ hf (ρ.injective (MulOpposite.unop_injective ?_))⟩
      rwa [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, map_zero,
        MulOpposite.unop_zero, ← mul_assoc]

/-- Conjugacy specification for `inducedAntiOrderIso`: `(ρ (vertexIdem x)).unop` is unit-conjugate
to `vertexIdem (OrderDual.ofDual (inducedAntiOrderIso ρ x))`. -/
theorem exists_unit_antiMap_vertexIdem_eq
    (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ) (x : X) :
    ∃ u : (FinitaryIncidenceAlgebra K Y)ˣ,
      (ρ (vertexIdem x)).unop =
        (u : FinitaryIncidenceAlgebra K Y) *
          vertexIdem (OrderDual.ofDual (inducedAntiOrderIso ρ x)) *
          (↑u⁻¹ : FinitaryIncidenceAlgebra K Y) :=
  inducedAntiFun_spec ρ x

/-- Uniqueness characterization of `inducedAntiOrderIso`: if `(ρ (vertexIdem x)).unop` is
unit-conjugate to `vertexIdem (OrderDual.ofDual y)`, then `y = inducedAntiOrderIso ρ x`. -/
theorem eq_inducedAntiOrderIso_of_conj
    (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ) {x : X} {y : Yᵒᵈ}
    (h : ∃ u : (FinitaryIncidenceAlgebra K Y)ˣ,
      (ρ (vertexIdem x)).unop =
        (u : FinitaryIncidenceAlgebra K Y) * vertexIdem (OrderDual.ofDual y) *
          (↑u⁻¹ : FinitaryIncidenceAlgebra K Y)) :
    y = inducedAntiOrderIso ρ x := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := exists_unit_antiMap_vertexIdem_eq ρ x
  exact OrderDual.ofDual.injective (eq_of_conj_vertexIdem_eq_conj_vertexIdem (hu.symm.trans hv))

@[simp] theorem inducedOrderIso_refl :
    inducedOrderIso (AlgEquiv.refl : FinitaryIncidenceAlgebra K X ≃ₐ[K]
      FinitaryIncidenceAlgebra K X) = OrderIso.refl X :=
  OrderIso.ext <| funext fun x ↦ (eq_inducedOrderIso_of_conj _ ⟨1, by simp⟩).symm

/-- `inducedOrderIso` respects composition of `K`-algebra isomorphisms. -/
theorem inducedOrderIso_trans
    (η₁ : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y)
    (η₂ : FinitaryIncidenceAlgebra K Y ≃ₐ[K] FinitaryIncidenceAlgebra K Z) :
    inducedOrderIso (η₁.trans η₂) = (inducedOrderIso η₁).trans (inducedOrderIso η₂) := by
  ext x; symm
  obtain ⟨u, hu⟩ := exists_unit_map_vertexIdem_eq η₁ x
  obtain ⟨v, hv⟩ := exists_unit_map_vertexIdem_eq η₂ (inducedOrderIso η₁ x)
  let u' : (FinitaryIncidenceAlgebra K Z)ˣ := Units.map η₂.toAlgHom.toMonoidHom u
  refine eq_inducedOrderIso_of_conj (η₁.trans η₂) ⟨u' * v, ?_⟩
  change η₂ (η₁ (vertexIdem x)) = _
  rw [hu, map_mul, map_mul, hv]
  exact units_mul_conj u' v _

@[simp] theorem inducedOrderIso_symm
    (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y) :
    inducedOrderIso η.symm = (inducedOrderIso η).symm := by ext x; rfl

@[simp] theorem inducedOrderIso_conj (u : (FinitaryIncidenceAlgebra K X)ˣ) :
    inducedOrderIso (AlgEquiv.conj (K := K) u) = OrderIso.refl X :=
  OrderIso.ext <| funext fun x ↦
    (eq_inducedOrderIso_of_conj _ ⟨u, AlgEquiv.conj_apply u (vertexIdem x)⟩).symm

@[simp] theorem inducedAntiOrderIso_antiSymm
    (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ) :
    inducedAntiOrderIso (AlgEquiv.antiSymm ρ) = OrderIso.antiSymm (inducedAntiOrderIso ρ) := by
  ext y; rw [OrderIso.antiSymm_apply]; rfl

/-- Composing two `K`-algebra anti-isomorphisms induces `antiCompAnti` of their induced poset
anti-isomorphisms. -/
theorem inducedOrderIso_antiCompAnti
    (ρ₁ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ)
    (ρ₂ : FinitaryIncidenceAlgebra K Y ≃ₐ[K] (FinitaryIncidenceAlgebra K Z)ᵐᵒᵖ) :
    inducedOrderIso (AlgEquiv.antiCompAnti ρ₁ ρ₂) =
      OrderIso.antiCompAnti (inducedAntiOrderIso ρ₁) (inducedAntiOrderIso ρ₂) := by
  ext x; symm
  obtain ⟨u, hu⟩ := exists_unit_antiMap_vertexIdem_eq ρ₁ x
  obtain ⟨v, hv⟩ := exists_unit_antiMap_vertexIdem_eq ρ₂
    (OrderDual.ofDual (inducedAntiOrderIso ρ₁ x))
  refine eq_inducedOrderIso_of_conj (AlgEquiv.antiCompAnti ρ₁ ρ₂) ⟨antiMapUnit ρ₂ u * v, ?_⟩
  rw [AlgEquiv.antiCompAnti_apply, hu, unop_antiMap_conj, hv, units_mul_conj]
  simp only [OrderIso.antiCompAnti_apply]

/-- Precomposing an anti-isomorphism `ρ` with an isomorphism `η` induces `isoCompAnti`. -/
theorem inducedAntiOrderIso_comp_aut
    (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y)
    (ρ : FinitaryIncidenceAlgebra K Y ≃ₐ[K] (FinitaryIncidenceAlgebra K Z)ᵐᵒᵖ) :
    inducedAntiOrderIso (η.trans ρ) =
      OrderIso.isoCompAnti (inducedOrderIso η) (inducedAntiOrderIso ρ) := by
  ext x; symm
  obtain ⟨u, hu⟩ := exists_unit_map_vertexIdem_eq η x
  obtain ⟨v, hv⟩ := exists_unit_antiMap_vertexIdem_eq ρ (inducedOrderIso η x)
  have h := eq_inducedAntiOrderIso_of_conj (η.trans ρ) (x := x)
    (y := (OrderIso.isoCompAnti (inducedOrderIso η) (inducedAntiOrderIso ρ)) x)
    ⟨antiMapUnit ρ u * v, ?_⟩
  · exact congrArg OrderDual.ofDual h
  · change (ρ (η (vertexIdem x))).unop = _
    rw [hu, unop_antiMap_conj, hv, units_mul_conj]
    simp only [OrderIso.isoCompAnti_apply]

/-- Postcomposing an anti-isomorphism `ρ` with `AlgEquiv.op η` induces `antiCompIso`. -/
theorem inducedAntiOrderIso_comp_op
    (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ)
    (η : FinitaryIncidenceAlgebra K Y ≃ₐ[K] FinitaryIncidenceAlgebra K Z) :
    inducedAntiOrderIso (ρ.trans (AlgEquiv.op η)) =
      OrderIso.antiCompIso (inducedAntiOrderIso ρ) (inducedOrderIso η) := by
  ext x; symm
  obtain ⟨u, hu⟩ := exists_unit_antiMap_vertexIdem_eq ρ x
  obtain ⟨v, hv⟩ := exists_unit_map_vertexIdem_eq η
    (OrderDual.ofDual (inducedAntiOrderIso ρ x))
  let u' : (FinitaryIncidenceAlgebra K Z)ˣ := Units.map η.toAlgHom.toMonoidHom u
  have h := eq_inducedAntiOrderIso_of_conj (ρ.trans (AlgEquiv.op η)) (x := x)
    (y := (OrderIso.antiCompIso (inducedAntiOrderIso ρ) (inducedOrderIso η)) x) ⟨u' * v, ?_⟩
  · exact congrArg OrderDual.ofDual h
  · change η (ρ (vertexIdem x)).unop = _
    rw [hu, map_mul, map_mul, hv]
    change (u' : FinitaryIncidenceAlgebra K Z) * (_ : _) *
      (↑u'⁻¹ : FinitaryIncidenceAlgebra K Z) = _
    simpa only [OrderIso.antiCompIso_apply, OrderDual.ofDual_toDual] using units_mul_conj u' v _

@[simp] theorem inducedAntiOrderIso_conjAntiAut
    (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K X)ᵐᵒᵖ)
    (u : (FinitaryIncidenceAlgebra K X)ˣ) :
    inducedAntiOrderIso (ρ.conjAntiAut u) = inducedAntiOrderIso ρ := by
  ext x
  obtain ⟨v, hv⟩ := exists_unit_antiMap_vertexIdem_eq ρ x
  have h := eq_inducedAntiOrderIso_of_conj (ρ.conjAntiAut u) (x := x)
    (y := inducedAntiOrderIso ρ x) ⟨u * v, ?_⟩
  · exact congrArg OrderDual.ofDual h.symm
  · rw [AlgEquiv.unop_conjAntiAut_apply, hv, units_mul_conj]

/-- Every involutive `K`-algebra anti-automorphism `ρ` of `FinitaryIncidenceAlgebra K X` induces a
poset involution `inducedAntiOrderIso ρ` on `X`. -/
theorem isPosetInvolution_inducedAntiOrderIso
    {ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K X)ᵐᵒᵖ}
    (hρ : AlgEquiv.IsInvolution ρ) : Order.IsPosetInvolution (inducedAntiOrderIso ρ) := by
  rw [Order.isPosetInvolution_iff_antiCompAnti_eq_refl, ← inducedOrderIso_antiCompAnti]
  have hsq : AlgEquiv.antiCompAnti ρ ρ = AlgEquiv.refl :=
    AlgEquiv.ext fun x ↦ by simpa [AlgEquiv.antiCompAnti_apply] using hρ.apply_apply x
  rw [hsq, inducedOrderIso_refl]

/-! ### 6. Idealization Poset Reconstruction on $D(X, K)$ -/

section IdealizationIso
variable (Ψ : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) ≃ₐ[K]
  TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y))

/-- Canonical poset isomorphism `X ≃o Y` induced by any `K`-algebra isomorphism
`Ψ : D(X, K) ≃ₐ[K] D(Y, K)` over a field `K`. -/
noncomputable def idealizationInducedOrderIso : X ≃o Y :=
  inducedOrderIso (idealizationBaseAlgEquiv Ψ)

theorem idealizationInducedOrderIso_def :
    idealizationInducedOrderIso Ψ =
      inducedOrderIso
        (TrivSqZeroExt.fstAlgEquiv Ψ (fst_map_inr_eq_zero Ψ) (fst_symm_map_inr_eq_zero Ψ)) := (rfl)

/-- Conjugacy specification for `idealizationInducedOrderIso` inside `D(Y, K)`. -/
theorem exists_unit_idealization_map_inl_vertexIdem_eq (x : X) :
    ∃ U : (TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y))ˣ,
      Ψ (TrivSqZeroExt.inl (vertexIdem x)) =
        (U : TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y)) *
          TrivSqZeroExt.inl (vertexIdem (idealizationInducedOrderIso Ψ x)) *
          (↑U⁻¹ : TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y)) := by
  let DY := TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y)
  let E : DY := Ψ (TrivSqZeroExt.inl (vertexIdem x))
  have hE : IsIdempotentElem E := by
    change E * E = E
    rw [← map_mul, ← TrivSqZeroExt.inl_mul, (isIdempotentElem_vertexIdem x).eq]
  let P : DYˣ := TrivSqZeroExt.peirceConjUnit E hE
  obtain ⟨u, hu⟩ := exists_unit_map_vertexIdem_eq (idealizationBaseAlgEquiv Ψ) x
  let V : DYˣ := Units.map (TrivSqZeroExt.inlAlgHom K _ _).toMonoidHom u
  have hV : (TrivSqZeroExt.inl E.fst : DY) =
      (V : DY) * TrivSqZeroExt.inl (vertexIdem (idealizationInducedOrderIso Ψ x)) *
        (↑V⁻¹ : DY) := by
    have hEfst : E.fst = idealizationBaseAlgEquiv Ψ (vertexIdem x) :=
      (idealizationBaseAlgEquiv_apply Ψ (vertexIdem x)).symm
    rw [hEfst, hu, TrivSqZeroExt.inl_mul, TrivSqZeroExt.inl_mul]; rfl
  refine ⟨P * V, ?_⟩
  change E = _
  rw [← TrivSqZeroExt.peirceConjUnit_mul_inl_fst_mul_inv E hE, hV, units_mul_conj]

/-- Uniqueness of `idealizationInducedOrderIso` via unit conjugacy in `D(Y, K)`. -/
theorem eq_idealizationInducedOrderIso_of_conj {x : X} {y : Y}
    (h : ∃ U : (TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y))ˣ,
      Ψ (TrivSqZeroExt.inl (vertexIdem x)) =
        (U : TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y)) *
          TrivSqZeroExt.inl (vertexIdem y) *
          (↑U⁻¹ : TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y))) :
    y = idealizationInducedOrderIso Ψ x := by
  obtain ⟨U, hU⟩ := h
  have hfst := congrArg TrivSqZeroExt.fst hU
  rw [← idealizationBaseAlgEquiv_apply Ψ, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_inl] at hfst
  let u : (FinitaryIncidenceAlgebra K Y)ˣ :=
    Units.map (TrivSqZeroExt.fstHom K _ _).toMonoidHom U
  exact eq_inducedOrderIso_of_conj (idealizationBaseAlgEquiv Ψ) ⟨u, hfst⟩

end IdealizationIso

section IdealizationAntiIso
variable (Φ : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) ≃ₐ[K]
  (TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y))ᵐᵒᵖ)

/-- Canonical poset anti-isomorphism `X ≃o Yᵒᵈ` induced by any `K`-algebra anti-isomorphism
`Φ : D(X, K) ≃ₐ[K] D(Y, K)ᵐᵒᵖ` over a field `K`. -/
noncomputable def idealizationInducedAntiOrderIso : X ≃o Yᵒᵈ :=
  inducedAntiOrderIso (idealizationBaseAntiAlgEquiv Φ)

theorem idealizationInducedAntiOrderIso_def :
    idealizationInducedAntiOrderIso Φ =
      inducedAntiOrderIso
        (TrivSqZeroExt.fstAntiAlgEquiv Φ (fst_unop_map_inr_eq_zero Φ)
          (fst_symm_op_inr_eq_zero Φ)) := (rfl)

/-- Conjugacy specification for `idealizationInducedAntiOrderIso` inside `D(Y, K)`. -/
theorem exists_unit_idealization_antiMap_inl_vertexIdem_eq (x : X) :
    ∃ U : (TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y))ˣ,
      (Φ (TrivSqZeroExt.inl (vertexIdem x))).unop =
        (U : TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y)) *
          TrivSqZeroExt.inl (vertexIdem (OrderDual.ofDual (idealizationInducedAntiOrderIso Φ x))) *
            (↑U⁻¹ : TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y)) := by
  let DY := TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y)
  let E : DY := (Φ (TrivSqZeroExt.inl (vertexIdem x))).unop
  have hE : IsIdempotentElem E := by
    change E * E = E
    rw [← MulOpposite.unop_mul, ← map_mul, ← TrivSqZeroExt.inl_mul,
      (isIdempotentElem_vertexIdem x).eq]
  let P : DYˣ := TrivSqZeroExt.peirceConjUnit E hE
  obtain ⟨u, hu⟩ := exists_unit_antiMap_vertexIdem_eq (idealizationBaseAntiAlgEquiv Φ) x
  let V : DYˣ := Units.map (TrivSqZeroExt.inlAlgHom K _ _).toMonoidHom u
  have hV : (TrivSqZeroExt.inl E.fst : DY) =
      (V : DY) *
        TrivSqZeroExt.inl (vertexIdem (OrderDual.ofDual (idealizationInducedAntiOrderIso Φ x))) *
        (↑V⁻¹ : DY) := by
    have hEfst : E.fst = (idealizationBaseAntiAlgEquiv Φ (vertexIdem x)).unop :=
      (unop_idealizationBaseAntiAlgEquiv_apply Φ (vertexIdem x)).symm
    rw [hEfst, hu, TrivSqZeroExt.inl_mul, TrivSqZeroExt.inl_mul]; rfl
  refine ⟨P * V, ?_⟩
  change E = _
  rw [← TrivSqZeroExt.peirceConjUnit_mul_inl_fst_mul_inv E hE, hV, units_mul_conj]

/-- Uniqueness of `idealizationInducedAntiOrderIso` via unit conjugacy in `D(Y, K)`. -/
theorem eq_idealizationInducedAntiOrderIso_of_conj {x : X} {y : Yᵒᵈ}
    (h : ∃ U : (TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y))ˣ,
      (Φ (TrivSqZeroExt.inl (vertexIdem x))).unop =
        (U : TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y)) *
          TrivSqZeroExt.inl (vertexIdem (OrderDual.ofDual y)) *
          (↑U⁻¹ : TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y))) :
    y = idealizationInducedAntiOrderIso Φ x := by
  obtain ⟨U, hU⟩ := h
  have hfst := congrArg TrivSqZeroExt.fst hU
  rw [← unop_idealizationBaseAntiAlgEquiv_apply Φ, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_inl] at hfst
  let u : (FinitaryIncidenceAlgebra K Y)ˣ :=
    Units.map (TrivSqZeroExt.fstHom K _ _).toMonoidHom U
  exact eq_inducedAntiOrderIso_of_conj (idealizationBaseAntiAlgEquiv Φ) ⟨u, hfst⟩

end IdealizationAntiIso

/-- Every involutive `K`-algebra anti-automorphism `Φ` of `D(X, K)` induces a poset involution on
`X`. -/
theorem isPosetInvolution_idealizationInducedAntiOrderIso
    {Φ : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) ≃ₐ[K]
      (TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X))ᵐᵒᵖ}
    (hΦ : AlgEquiv.IsInvolution Φ) :
    Order.IsPosetInvolution (idealizationInducedAntiOrderIso Φ) := by
  apply isPosetInvolution_inducedAntiOrderIso
  rw [AlgEquiv.isInvolution_iff]; intro f
  have h := congrArg TrivSqZeroExt.fst (hΦ.apply_apply (TrivSqZeroExt.inl f))
  have hsplit : (Φ (TrivSqZeroExt.inl f)).unop =
      TrivSqZeroExt.inl (Φ (TrivSqZeroExt.inl f)).unop.fst +
        TrivSqZeroExt.inr (Φ (TrivSqZeroExt.inl f)).unop.snd :=
    (TrivSqZeroExt.inl_fst_add_inr_snd_eq _).symm
  rw [unop_idealizationBaseAntiAlgEquiv_apply, unop_idealizationBaseAntiAlgEquiv_apply]
  rwa [hsplit, map_add, MulOpposite.unop_add, TrivSqZeroExt.fst_add,
    fst_unop_map_inr_eq_zero Φ, add_zero] at h

end PrimitiveIdempotentsField

/-! ### 7. Non-Locally-Finite Intended-Domain Witness -/

section NonLocallyFiniteWitness

/-- On the non-locally-finite bounded poset `P = WithBot (WithTop (Order.AntichainPoset ℕ))`, `P`
is connected (`Algebra.IsCentral ℚ (FI(P, ℚ))`), and `vertexIdem ⊥ + stdUnit ⊥ ⊤` is a strictly
non-diagonal primitive idempotent in `FI(P, ℚ)` conjugate via `idemConjUnit` to `vertexIdem ⊥`. -/
theorem exists_nonDiag_primitiveIdempotent_antichainPoset :
    Order.IsConnected (WithBot (WithTop (Order.AntichainPoset ℕ))) ∧
      ∃ e : FinitaryIncidenceAlgebra ℚ (WithBot (WithTop (Order.AntichainPoset ℕ))),
        TauCeti.IsPrimitiveIdempotent e ∧ e ≠ diag (fun x ↦ e x x) ∧
          diag (fun x ↦ e x x) = vertexIdem ⊥ := by
  let P := WithBot (WithTop (Order.AntichainPoset ℕ))
  have hconn : Order.IsConnected P :=
    Order.IsConnected.of_exists_comparable ⟨⊥, fun _ ↦ Or.inr bot_le⟩
  let e : FinitaryIncidenceAlgebra ℚ P := vertexIdem (⊥ : P) + stdUnit (⊥ : P) ⊤
  have hbt : (⊥ : P) ≠ (⊤ : P) := WithBot.bot_ne_coe
  have he_idem : IsIdempotentElem e := by
    change e * e = e; simp only [e, mul_add, add_mul]
    rw [stdUnit_mul_stdUnit_same le_rfl le_rfl, stdUnit_mul_stdUnit_same le_rfl bot_le,
      stdUnit_mul_stdUnit_of_ne hbt.symm, stdUnit_mul_stdUnit_of_ne hbt.symm, add_zero, add_zero]
  have hdiag : diag (fun x ↦ e x x) = vertexIdem (⊥ : P) := by
    ext x y _; classical
    by_cases hxy : x = y
    · subst hxy
      have hne : (x, x) ≠ ((⊥ : P), (⊤ : P)) := fun hp ↦
        hbt ((congrArg Prod.fst hp).symm.trans (congrArg Prod.snd hp))
      rw [diag_apply_self, add_apply, stdUnit_apply_of_ne hne, add_zero]
    · rw [diag_apply_of_ne _ hxy,
        vertexIdem_apply_of_ne (fun hp ↦ hxy ((congrArg Prod.fst hp).trans
          (congrArg Prod.snd hp).symm))]
  have hprim : TauCeti.IsPrimitiveIdempotent e := by
    rw [← idemConjUnit_mul_diag_mul_inv he_idem, hdiag]
    exact IsPrimitiveIdempotent.conj (idemConjUnit he_idem)
      (isPrimitiveIdempotent_vertexIdem (⊥ : P))
  have hne_diag : e ≠ diag (fun x ↦ e x x) := fun h ↦ by
    have hval := congrArg (fun f : FinitaryIncidenceAlgebra ℚ P ↦ f ⊥ ⊤) h
    rw [diag_apply_of_ne _ hbt] at hval
    have h1 : e ⊥ ⊤ = 1 := by
      have hne : ((⊥ : P), (⊤ : P)) ≠ ((⊥ : P), (⊥ : P)) :=
        fun hp ↦ hbt (congrArg Prod.snd hp).symm
      simp [e, vertexIdem_apply_of_ne hne]
    exact one_ne_zero (h1.symm.trans hval)
  exact ⟨hconn, e, hprim, hne_diag, hdiag⟩

end NonLocallyFiniteWitness

end FinitaryIncidenceAlgebra

end PaperLib
