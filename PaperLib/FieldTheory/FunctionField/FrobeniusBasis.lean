module

public import PaperLib.FieldTheory.FunctionField.SingularityDegree

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Frobenius Power Bases and Local Frobenius Generators

Let `F / K` be a regular algebraic function field of one variable over a field `K` of prime
characteristic `p`, and let `P : Place K F` be a place of `F / K`. Writing `F_n = K · F^{p^n}`
(`FunctionField.frobeniusPullback K F p n`) and `P_n = P|_{F_n}` (`TauCeti.Place.restrictFrob`),
this module transports the `K^{1/p}`-singularity degree `Δ(P)` into `F_1 / K`, constructs the
canonical `F_1`-power basis `1, w, …, w^{p-1}` of `F / F_1` for any `w ∉ F_1`, and proves
existence and ramified/inert criteria for monogenic local Frobenius generators
`𝒪_P = ⨁ 𝒪_{P_1} w^j`.

## Main declarations

* `FunctionField.frobeniusPullbackAddEquiv`, `TauCeti.Place.map_restrictFrob_restrictFrob`,
  `TauCeti.Place.degree_restrictFrob_restrictFrob`, `TauCeti.Place.ord_restrictFrob_restrictFrob`,
  `TauCeti.Place.frobeniusSpanIntegers`, `TauCeti.Place.frobSingularityDegree_eq_finrank`,
  `TauCeti.Place.frobSingularityDegree_eq_finrank_integers`,
  `TauCeti.Place.finiteDimensional_quotient_frobeniusSpanIntegers`,
  `TauCeti.Place.frobSingularityDegree_map`,
  `TauCeti.Place.frobSingularityDegree_restrictFrob_restrictFrob`: composition of iterated Frobenius
  pullbacks and transport of `Δ(P)` to `dim_K(𝒪_{P_1} ⧸ K · 𝒪_P^p)`.
* `FunctionField.adjoin_frobeniusPullback_one_eq_top`, `FunctionField.frobeniusPowerBasis`,
  `FunctionField.frobeniusPowerBasis_apply`, `FunctionField.pow_notMem_frobeniusPullback_two`:
  `F_1`-power basis `1, w, …, w^{p-1}` attached to any `w ∉ F_1` and preservation of `w^p ∉ F_2`.
* `TauCeti.Place.IsLocalFrobeniusGenerator`,
  `TauCeti.Place.isLocalFrobeniusGenerator_of_ramificationIdx_eq_of_ord_eq_one`,
  `TauCeti.Place.isLocalFrobeniusGenerator_of_relativeDegree_eq_one_of_ord_eq_one`,
  `TauCeti.Place.isLocalFrobeniusGenerator_of_residue_notMem`,
  `TauCeti.Place.exists_isLocalFrobeniusGenerator`: monogenic local `𝒪_{P_1}`-bases of `𝒪_P` and
  sufficient ramified and inert criteria.

## References

* K.-O. Stöhr, *On singular primes in function fields*, Arch. Math. (Basel) 50 (1988), 156–163.
-/

public section

noncomputable section

open Module TauCeti
open scoped IntermediateField


namespace FunctionField

section PullbackAdd

variable (K F : Type*) [Field K] [Field F] [Algebra K F] (p : ℕ) [ExpChar F p]

/-- Canonical `K`-algebra isomorphism identifying the `n`-th Frobenius pullback of the `m`-th
Frobenius pullback `F_m` with the `(m + n)`-th Frobenius pullback `F_{m + n}`. -/
def frobeniusPullbackAddEquiv (m n : ℕ) :
    frobeniusPullback K (frobeniusPullback K F p m) p n ≃ₐ[K]
      frobeniusPullback K F p (m + n) where
  toFun y := ⟨((y : frobeniusPullback K F p m) : F), by
    rw [← map_val_frobeniusPullback p m n]
    exact ⟨y.1, y.2, rfl⟩⟩
  invFun z := ⟨⟨(z : F), frobeniusPullback_antitone K F p (Nat.le_add_right m n) z.2⟩, by
    have hz : (z : F) ∈
        (frobeniusPullback K (frobeniusPullback K F p m) p n).map
          (frobeniusPullback K F p m).val := by
      rw [map_val_frobeniusPullback p m n]
      exact z.2
    obtain ⟨u, hu, huz⟩ := hz
    have heq : (⟨(z : F), frobeniusPullback_antitone K F p (Nat.le_add_right m n) z.2⟩ :
        frobeniusPullback K F p m) = u := Subtype.ext huz.symm
    exact heq ▸ hu⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem coe_frobeniusPullbackAddEquiv (m n : ℕ)
    (y : frobeniusPullback K (frobeniusPullback K F p m) p n) :
    ((frobeniusPullbackAddEquiv K F p m n y : frobeniusPullback K F p (m + n)) : F) =
      ((y : frobeniusPullback K F p m) : F) := by
  rfl

@[simp]
theorem coe_frobeniusPullbackAddEquiv_symm (m n : ℕ)
    (y : frobeniusPullback K F p (m + n)) :
    (((frobeniusPullbackAddEquiv K F p m n).symm y : frobeniusPullback K F p m) : F) =
      (y : F) := by
  rfl

end PullbackAdd

end FunctionField

namespace TauCeti.Place

open FunctionField

section Transport

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem map_restrict_restrict_of_coe {L : IntermediateField K F}
    {S : IntermediateField K L} {T : IntermediateField K F}
    [Algebra.IsIntegral L F] [Algebra.IsIntegral S L] [Algebra.IsIntegral T F]
    (e : S ≃ₐ[K] T) (he : ∀ z : T, (((e.symm z : S) : L) : F) = (z : F)) (P : Place K F) :
    ((P.restrict K L).restrict K S).map e = P.restrict K T := by
  apply integers_injective
  ext z
  rw [mem_integers_map_iff, mem_integers_restrict_iff, mem_integers_restrict_iff,
    mem_integers_restrict_iff]
  change (((e.symm z : S) : L) : F) ∈ P.integers ↔ (z : F) ∈ P.integers
  rw [he z]

/-- The `K`-linear span `K · 𝒪_P^p` inside the first Frobenius pullback `F_1 = K · F^p` generated
by all `p`-th powers of elements regular at `P`. -/
def frobeniusSpanIntegers (p : ℕ) [ExpChar F p] (P : Place K F) :
    Submodule K (frobeniusPullback K F p 1) :=
  Submodule.span K {x : frobeniusPullback K F p 1 | ∃ z ∈ P.integers, (x : F) = z ^ p}

theorem frobeniusSpanIntegers_def (p : ℕ) [ExpChar F p] (P : Place K F) :
    P.frobeniusSpanIntegers p =
      Submodule.span K {x : frobeniusPullback K F p 1 | ∃ z ∈ P.integers, (x : F) = z ^ p} := by
  rfl

theorem pow_mem_frobeniusSpanIntegers (p : ℕ) [ExpChar F p] (P : Place K F) {z : F}
    (hz : z ∈ P.integers) :
    (⟨z ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 z⟩ :
      frobeniusPullback K F p 1) ∈ P.frobeniusSpanIntegers p :=
  Submodule.subset_span ⟨z, hz, rfl⟩

variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- Canonical `𝒪_{P_n}`-algebra structure on `𝒪_P`. -/
instance instAlgebraIntegersRestrictFrob (P : Place K F) (n : ℕ) :
    Algebra (P.restrictFrob p n).integers P.integers :=
  instAlgebraIntegers (k := K) (F := frobeniusPullback K F p n) (P' := P)

/-- The inclusion `𝒪_{P_n} → 𝒪_P` is a local ring homomorphism. -/
instance instIsLocalHomIntegersRestrictFrob (P : Place K F) (n : ℕ) :
    IsLocalHom (algebraMap (P.restrictFrob p n).integers P.integers) :=
  instIsLocalHomIntegers (k := K) (F := frobeniusPullback K F p n) (P' := P)

/-- Every element of `K · 𝒪_P^p` is regular at `P_1 = P|_{F_1}`. -/
theorem frobeniusSpanIntegers_le_filtration_zero (P : Place K F) :
    P.frobeniusSpanIntegers p ≤ (P.restrictFrob p 1).filtration 0 := by
  rw [frobeniusSpanIntegers_def, Submodule.span_le]
  rintro x ⟨z, hz, hx⟩
  change x ∈ (P.restrictFrob p 1).filtration 0
  rw [(P.restrictFrob p 1).mem_filtration_zero_iff, restrictFrob_def, mem_integers_restrict_iff]
  change (x : F) ∈ P.integers
  rw [hx]
  exact Subring.pow_mem _ hz p

/-- Transporting `(P.restrictFrob p m).restrictFrob p n` along `frobeniusPullbackAddEquiv` gives
`P.restrictFrob p (m + n)`. -/
theorem map_restrictFrob_restrictFrob (P : Place K F) (m n : ℕ) :
    ((P.restrictFrob p m).restrictFrob p n).map (frobeniusPullbackAddEquiv K F p m n) =
      P.restrictFrob p (m + n) :=
  map_restrict_restrict_of_coe (frobeniusPullbackAddEquiv K F p m n) (fun _ ↦ rfl) P

/-- Compatibility of place degrees under iterated Frobenius restriction:
`deg((P_m)_n) = deg(P_{m + n})`. -/
@[simp]
theorem degree_restrictFrob_restrictFrob (P : Place K F) (m n : ℕ) :
    ((P.restrictFrob p m).restrictFrob p n).degree = (P.restrictFrob p (m + n)).degree := by
  rw [← map_restrictFrob_restrictFrob p P m n, degree_map]

/-- Compatibility of orders under iterated Frobenius restriction. -/
@[simp]
theorem ord_restrictFrob_restrictFrob (P : Place K F) (m n : ℕ)
    (y : frobeniusPullback K (frobeniusPullback K F p m) p n) :
    (P.restrictFrob p (m + n)).ord (frobeniusPullbackAddEquiv K F p m n y) =
      ((P.restrictFrob p m).restrictFrob p n).ord y := by
  rw [← map_restrictFrob_restrictFrob p P m n, ord_map_apply]

section CharPK

variable [CharP K p]

private theorem rank_singularityQuotient_eq_frobeniusQuotient (hF : IsFunctionField K F)
    (P : Place K F) :
    Module.rank (invFrobField K p 1)
      (P.singularityQuotient (invFrobField K p 1) (frobConstantExt K F p 1)) =
      Module.rank K
        (↥((P.restrictFrob p 1).filtration 0) ⧸
          (P.frobeniusSpanIntegers p).submoduleOf ((P.restrictFrob p 1).filtration 0)) := by
  let σ := invFrobFieldEquiv K p 1
  let τ := frobConstantExtEquiv K F p 1
  have _ : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
    ⟨RingHom.ext σ.left_inv, RingHom.ext σ.right_inv⟩
  have _ : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
    ⟨RingHom.ext σ.right_inv, RingHom.ext σ.left_inv⟩
  have _ : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  have hF' := isFunctionField_frobConstantExt K F p hF 1
  have hInt (z : frobConstantExt K F p 1) :
      z ∈ P.integralClosureSubmodule (invFrobField K p 1) (frobConstantExt K F p 1) ↔
        τ z ∈ (P.restrictFrob p 1).filtration 0 := by
    rw [mem_integralClosureSubmodule_iff_forall_restrict_eq _ _ P hF',
      (P.restrictFrob p 1).mem_filtration_zero_iff, ← map_extendFrob_eq_restrictFrob p hF P 1,
      mem_integers_iff, valuation_equivOfRingEquiv, RingEquiv.symm_apply_apply,
      ← mem_integers_iff]
    exact ⟨fun h ↦ h (P.extendFrob p hF 1) (restrict_extendFrob p hF P 1),
      fun h Q hQ ↦ (eq_extendFrob_of_restrict_eq p hF hQ) ▸ h⟩
  let f : frobConstantExt K F p 1 →ₛₗ[σ.toRingHom] frobeniusPullback K F p 1 :=
    { toFun := τ
      map_add' := τ.map_add
      map_smul' := fun c z ↦ by
        simp only [Algebra.smul_def, map_mul, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        rw [frobConstantExtEquiv_algebraMap_invFrobField] }
  have hSpan_map : Submodule.map f
      (P.constantSpanIntegers (invFrobField K p 1) (frobConstantExt K F p 1)) =
      P.frobeniusSpanIntegers p := by
    rw [constantSpanIntegers_def, frobeniusSpanIntegers_def, LinearMap.map_span]
    congr 1; ext x; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨z, hz, ?_⟩
      change (τ (algebraMap F (frobConstantExt K F p 1) z) : F) = z ^ p
      simpa only [pow_one] using coe_frobConstantExtEquiv_algebraMap K F p 1 z
    · rintro ⟨z, hz, hx⟩
      refine ⟨algebraMap F (frobConstantExt K F p 1) z, ⟨z, hz, rfl⟩, Subtype.ext ?_⟩
      change (τ (algebraMap F (frobConstantExt K F p 1) z) : F) = (x : F)
      rw [coe_frobConstantExtEquiv_algebraMap, pow_one, hx]
  have hSpan (z : frobConstantExt K F p 1) :
      z ∈ P.constantSpanIntegers (invFrobField K p 1) (frobConstantExt K F p 1) ↔
        τ z ∈ P.frobeniusSpanIntegers p := by
    rw [← hSpan_map, Submodule.mem_map]
    exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨w, hw, hwz⟩ ↦ (τ.injective hwz) ▸ hw⟩
  let eTop : ↥(P.integralClosureSubmodule (invFrobField K p 1) (frobConstantExt K F p 1)) ≃ₛₗ[
      σ.toRingHom] ↥((P.restrictFrob p 1).filtration 0) :=
    { toFun := fun z ↦ ⟨τ z.1, (hInt z.1).mp z.2⟩
      invFun := fun y ↦ ⟨τ.symm y.1, (hInt (τ.symm y.1)).mpr (by simp [τ, y.2])⟩
      left_inv := fun z ↦ Subtype.ext (τ.symm_apply_apply z.1)
      right_inv := fun y ↦ Subtype.ext (τ.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (τ.map_add x.1 y.1)
      map_smul' := fun c z ↦ Subtype.ext (f.map_smulₛₗ c z.1) }
  let p₁ := (P.constantSpanIntegers (invFrobField K p 1) (frobConstantExt K F p 1)).submoduleOf
    (P.integralClosureSubmodule (invFrobField K p 1) (frobConstantExt K F p 1))
  let p₂ := (P.frobeniusSpanIntegers p).submoduleOf ((P.restrictFrob p 1).filtration 0)
  let eQuot := Submodule.Quotient.equiv p₁ p₂ eTop (by
    ext ⟨y, hy⟩
    change ⟨y, hy⟩ ∈ Submodule.map eTop.toLinearMap p₁ ↔ y ∈ P.frobeniusSpanIntegers p
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨⟨z, _⟩, hzS, hzy⟩
      have hty : τ z = y := congrArg Subtype.val hzy
      exact hty ▸ (hSpan z).mp hzS
    · intro hyS
      exact ⟨⟨τ.symm y, (hInt (τ.symm y)).mpr (by simp [τ, hy])⟩,
        (hSpan (τ.symm y)).mpr (by simpa [τ] using hyS), Subtype.ext (τ.apply_symm_apply y)⟩)
  exact Cardinal.lift_inj.mp
    (lift_rank_eq_of_equiv_equiv σ eQuot.toAddEquiv σ.bijective eQuot.map_smulₛₗ)

/-- **Frobenius transport of `Δ(P)` into `F_1 / K`**: the `K^{1/p}`-singularity degree `Δ(P)`
equals the `K`-dimension of `𝒪_{P_1} ⧸ (K · 𝒪_P^p)`. -/
theorem frobSingularityDegree_eq_finrank (hF : IsFunctionField K F) (P : Place K F) :
    P.frobSingularityDegree p =
      Module.finrank K
        (↥((P.restrictFrob p 1).filtration 0) ⧸
          (P.frobeniusSpanIntegers p).submoduleOf ((P.restrictFrob p 1).filtration 0)) := by
  rw [frobSingularityDegree_def, singularityDegree_def, Module.finrank, Module.finrank,
    rank_singularityQuotient_eq_frobeniusQuotient p hF P]

private def filtrationZeroQuotientEquivIntegersQuotient (P : Place K F) :
    (↥((P.restrictFrob p 1).filtration 0) ⧸
      (P.frobeniusSpanIntegers p).submoduleOf ((P.restrictFrob p 1).filtration 0)) ≃ₗ[K]
      (↥(P.restrictFrob p 1).integers ⧸
        (P.frobeniusSpanIntegers p).comap
          (IsScalarTower.toAlgHom K (P.restrictFrob p 1).integers
            (frobeniusPullback K F p 1)).toLinearMap) := by
  let eTop : ↥((P.restrictFrob p 1).filtration 0) ≃ₗ[K] ↥(P.restrictFrob p 1).integers :=
    { toFun := fun x ↦ ⟨x.1, ((P.restrictFrob p 1).mem_filtration_zero_iff).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, ((P.restrictFrob p 1).mem_filtration_zero_iff).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ Subtype.ext <| by
        change c • x.1 = ((c • (⟨x.1, _⟩ : (P.restrictFrob p 1).integers) :
          (P.restrictFrob p 1).integers) : frobeniusPullback K F p 1)
        rw [Algebra.smul_def, Algebra.smul_def]
        rfl }
  refine Submodule.Quotient.equiv _ _ eTop ?_
  ext ⟨x, hx⟩
  simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap, eTop]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hxy : y.1 = x := congrArg Subtype.val hyx
    exact hxy ▸ hy
  · intro hxS
    exact ⟨⟨x, ((P.restrictFrob p 1).mem_filtration_zero_iff).mpr hx⟩, hxS, rfl⟩

/-- **Valuation-ring quotient form of `Δ(P)`**: `Δ(P)` is the `K`-dimension of the quotient of
`↥(P.restrictFrob p 1).integers` by the preimage of `P.frobeniusSpanIntegers p`. -/
theorem frobSingularityDegree_eq_finrank_integers (hF : IsFunctionField K F) (P : Place K F) :
    P.frobSingularityDegree p =
      Module.finrank K
        (↥(P.restrictFrob p 1).integers ⧸
          (P.frobeniusSpanIntegers p).comap
            (IsScalarTower.toAlgHom K (P.restrictFrob p 1).integers
              (frobeniusPullback K F p 1)).toLinearMap) := by
  rw [frobSingularityDegree_eq_finrank p hF P]
  exact (filtrationZeroQuotientEquivIntegersQuotient p P).finrank_eq

/-- For a regular function field `F / K`, the Frobenius quotient `𝒪_{P_1} ⧸ (K · 𝒪_P^p)` is
finite-dimensional over `K`. -/
theorem finiteDimensional_quotient_frobeniusSpanIntegers (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] (P : Place K F) :
    FiniteDimensional K
      (↥((P.restrictFrob p 1).filtration 0) ⧸
        (P.frobeniusSpanIntegers p).submoduleOf ((P.restrictFrob p 1).filtration 0)) := by
  have _ := (P.finiteDimensional_singularityQuotient_of_isAlgebraic hF hex
    (constantCompositum_frobConstantExt_eq_top K F p 1)).1
  have _ : Module.Free K
      (↥((P.restrictFrob p 1).filtration 0) ⧸
        (P.frobeniusSpanIntegers p).submoduleOf ((P.restrictFrob p 1).filtration 0)) :=
    .of_basis (Basis.ofVectorSpace K _)
  refine Module.rank_lt_aleph0_iff.mp ?_
  rw [← rank_singularityQuotient_eq_frobeniusQuotient p hF P]
  exact Module.rank_lt_aleph0 _ _

/-- Transport along a `K`-algebra isomorphism preserves `frobSingularityDegree`. -/
@[simp]
theorem frobSingularityDegree_map {E : Type*} [Field E] [Algebra K E] [CharP E p]
    (hF : IsFunctionField K F) (e : F ≃ₐ[K] E) (P : Place K F) :
    (P.map e).frobSingularityDegree p = P.frobSingularityDegree p := by
  have hE : IsFunctionField K E := by
    let _ : Algebra F E := e.toAlgHom.toAlgebra
    have _ : IsScalarTower K F E := .of_algebraMap_eq fun c ↦ (e.commutes c).symm
    have _ : FiniteDimensional F E :=
      Module.finite_of_finrank_pos (by
        have h1 : Module.finrank F E = 1 :=
          (Algebra.finrank_eq_one_iff_bijective_algebraMap (F := F) (E := E)).mpr e.bijective
        omega)
    exact hF.finite_extension
  rw [frobSingularityDegree_eq_finrank p hE, frobSingularityDegree_eq_finrank p hF]
  have hf1 : ∀ x : F, x ∈ frobeniusPullback K F p 1 → e x ∈ frobeniusPullback K E p 1 := by
    have hle : frobeniusPullback K F p 1 ≤ (frobeniusPullback K E p 1).comap e.toAlgHom := by
      rw [frobeniusPullback_def, IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, rfl⟩
      change e (z ^ p ^ 1) ∈ frobeniusPullback K E p 1
      rw [map_pow]
      exact pow_mem_frobeniusPullback K E p 1 (e z)
    exact fun x hx ↦ hle hx
  have hf2 : ∀ y : E, y ∈ frobeniusPullback K E p 1 → e.symm y ∈ frobeniusPullback K F p 1 := by
    have hle : frobeniusPullback K E p 1 ≤ (frobeniusPullback K F p 1).comap e.symm.toAlgHom := by
      rw [frobeniusPullback_def, IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, rfl⟩
      change e.symm (z ^ p ^ 1) ∈ frobeniusPullback K F p 1
      rw [map_pow]
      exact pow_mem_frobeniusPullback K F p 1 (e.symm z)
    exact fun y hy ↦ hle hy
  let eF1 : frobeniusPullback K F p 1 ≃ₐ[K] frobeniusPullback K E p 1 :=
    { toFun := fun x ↦ ⟨e x.1, hf1 x.1 x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, hf2 y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (e.map_mul x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
      commutes' := fun c ↦ Subtype.ext (e.commutes c) }
  have hmem (z : F) : z ∈ P.integers ↔ e z ∈ (P.map e).integers := by
    rw [mem_integers_map_iff, e.symm_apply_apply]
  have hQ (x : frobeniusPullback K F p 1) :
      x ∈ (P.restrictFrob p 1).filtration 0 ↔
        eF1 x ∈ ((P.map e).restrictFrob p 1).filtration 0 := by
    rw [(P.restrictFrob p 1).mem_filtration_zero_iff,
      ((P.map e).restrictFrob p 1).mem_filtration_zero_iff,
      restrictFrob_def, mem_integers_restrict_iff, restrictFrob_def, mem_integers_restrict_iff]
    exact hmem x.1
  have hSpan : Submodule.map eF1.toLinearMap (P.frobeniusSpanIntegers p) =
      (P.map e).frobeniusSpanIntegers p := by
    rw [frobeniusSpanIntegers_def, frobeniusSpanIntegers_def, LinearMap.map_span]
    congr 1; ext y; constructor
    · rintro ⟨x, ⟨z, hz, hxz⟩, rfl⟩
      exact ⟨e z, (hmem z).mp hz, by change e x.1 = (e z) ^ p; rw [hxz, map_pow]⟩
    · rintro ⟨z, hz, hyz⟩
      refine ⟨⟨(e.symm z) ^ p, by simpa only [pow_one] using
          pow_mem_frobeniusPullback K F p 1 (e.symm z)⟩,
        ⟨e.symm z, (hmem (e.symm z)).mpr (by simpa using hz), rfl⟩, Subtype.ext ?_⟩
      change e ((e.symm z) ^ p) = y.1
      rw [map_pow, e.apply_symm_apply, hyz]
  let eTop : ↥((P.restrictFrob p 1).filtration 0) ≃ₗ[K]
      ↥(((P.map e).restrictFrob p 1).filtration 0) :=
    { toFun := fun x ↦ ⟨eF1 x.1, (hQ x.1).mp x.2⟩
      invFun := fun y ↦ ⟨eF1.symm y.1, (hQ (eF1.symm y.1)).mpr (by simp [y.2])⟩
      left_inv := fun x ↦ Subtype.ext (eF1.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eF1.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (eF1.map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (eF1.toLinearMap.map_smul c x.1) }
  exact (Submodule.Quotient.equiv _ _ eTop (by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap, eTop]
    rw [← hSpan]
    simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply]
    exact ⟨fun ⟨⟨x, _⟩, hxS, hxy⟩ ↦ ⟨x, hxS, congrArg Subtype.val hxy⟩,
      fun ⟨x, hxS, hxy⟩ ↦ ⟨⟨x, (hQ x).mpr (hxy ▸ hy)⟩, hxS, Subtype.ext hxy⟩⟩)).symm.finrank_eq

/-- Compatibility of `Δ` with iterated Frobenius restriction:
`((P.restrictFrob p m).restrictFrob p n).frobSingularityDegree p =
(P.restrictFrob p (m + n)).frobSingularityDegree p`. -/
@[simp]
theorem frobSingularityDegree_restrictFrob_restrictFrob (hF : IsFunctionField K F)
    (P : Place K F) (m n : ℕ) :
    ((P.restrictFrob p m).restrictFrob p n).frobSingularityDegree p =
      (P.restrictFrob p (m + n)).frobSingularityDegree p := by
  rw [← map_restrictFrob_restrictFrob p P m n,
    frobSingularityDegree_map p
      (isFunctionField_frobeniusPullback p (isFunctionField_frobeniusPullback p hF m) n)]

end CharPK

end Transport

end TauCeti.Place

/-! ### 2. Frobenius power bases and local monogenic integral generators -/

namespace FunctionField

section PowerBasis

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- Any element `w ∈ F` outside the first Frobenius pullback `F_1 = K · F^p` generates `F` over
`F_1`. -/
theorem adjoin_frobeniusPullback_one_eq_top [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) {w : F} (hw : w ∉ frobeniusPullback K F p 1) :
    (frobeniusPullback K F p 1)⟮w⟯ = ⊤ := by
  set F₁ := frobeniusPullback K F p 1
  have _ : FiniteDimensional F₁ F := finiteDimensional_frobeniusPullback p hF 1
  have _ : Module.Free F₁ F₁⟮w⟯ := .of_basis (Basis.ofVectorSpace F₁ _)
  have _ : Module.Free F₁⟮w⟯ F := .of_basis (Basis.ofVectorSpace F₁⟮w⟯ _)
  have hdeg : Module.finrank F₁ F = p := finrank_frobeniusPullback_one p hF
  have hmul : Module.finrank F₁ F₁⟮w⟯ * Module.finrank F₁⟮w⟯ F = p :=
    (Module.finrank_mul_finrank F₁ F₁⟮w⟯ F).trans hdeg
  have hne1 : Module.finrank F₁ F₁⟮w⟯ ≠ 1 := fun h1 ↦ by
    have hbot : F₁⟮w⟯ = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
    have hw_bot : w ∈ (⊥ : IntermediateField F₁ F) :=
      hbot ▸ IntermediateField.mem_adjoin_simple_self F₁ w
    obtain ⟨u, hu⟩ := IntermediateField.mem_bot.mp hw_bot
    exact hw (hu ▸ u.2)
  have hdvd : Module.finrank F₁ F₁⟮w⟯ ∣ p := ⟨Module.finrank F₁⟮w⟯ F, hmul.symm⟩
  rw [((Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd).resolve_left hne1] at hmul
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp
    (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (hmul.trans (mul_one p).symm))

/-- The power basis `1, w, …, w^{p-1}` of `F` over `F_1 = K · F^p` attached to any element
`w ∉ F_1`. -/
def frobeniusPowerBasis [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    {w : F} (hw : w ∉ frobeniusPullback K F p 1) :
    Basis (Fin p) (frobeniusPullback K F p 1) F :=
  have _ : FiniteDimensional (frobeniusPullback K F p 1) F :=
    finiteDimensional_frobeniusPullback p hF 1
  let pb := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral w)
    (adjoin_frobeniusPullback_one_eq_top p hF hw)
  pb.basis.reindex (finCongr (pb.finrank.symm.trans (finrank_frobeniusPullback_one p hF)))

@[simp]
theorem frobeniusPowerBasis_apply [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    {w : F} (hw : w ∉ frobeniusPullback K F p 1) (j : Fin p) :
    frobeniusPowerBasis p hF hw j = w ^ (j : ℕ) := by
  simp [frobeniusPowerBasis]

private theorem finset_sum_pow_char {ι R : Type*} [CommRing R] [CharP R p]
    (s : Finset ι) (g : ι → R) : (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, g i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(Fact.out : p.Prime).ne_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

/-- If `w ∉ F_1 = K · F^p`, then `w ^ p ∉ F_2 = K · F^{p^2}`. -/
theorem pow_notMem_frobeniusPullback_two [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) {w : F} (hw : w ∉ frobeniusPullback K F p 1) :
    w ^ p ∉ frobeniusPullback K F p 2 := by
  intro hwp
  let b := frobeniusPowerBasis p hF hw
  have hle : frobeniusPullback K F p 1 ≤ frobeniusPullback K F p 2 := by
    rw [frobeniusPullback_def, IntermediateField.adjoin_le_iff]
    rintro _ ⟨z, rfl⟩
    change z ^ p ^ 1 ∈ frobeniusPullback K F p 2
    rw [pow_one]
    have hz : z = ∑ j : Fin p, (b.repr z j : F) * w ^ (j : ℕ) := by
      conv_lhs => rw [← b.sum_repr z]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [frobeniusPowerBasis_apply, Algebra.smul_def, IntermediateField.algebraMap_apply]
    rw [hz, finset_sum_pow_char p]
    refine Subfield.sum_mem _ fun j _ ↦ ?_
    rw [mul_pow, pow_right_comm w _ p]
    refine mul_mem ?_ (pow_mem hwp (j : ℕ))
    let u : frobeniusPullback K F p 1 := b.repr z j
    let u₂ : frobeniusPullback K (frobeniusPullback K F p 1) p 1 :=
      ⟨u ^ p, by simpa only [pow_one] using
        pow_mem_frobeniusPullback K (frobeniusPullback K F p 1) p 1 u⟩
    have hmap : ((u₂ : frobeniusPullback K F p 1) : F) ∈
        (frobeniusPullback K (frobeniusPullback K F p 1) p 1).map
          (frobeniusPullback K F p 1).val :=
      ⟨u₂.1, u₂.2, rfl⟩
    rw [map_val_frobeniusPullback p 1 1] at hmap
    exact hmap
  have heq : frobeniusPullback K F p 2 = frobeniusPullback K F p 1 :=
    le_antisymm (frobeniusPullback_antitone K F p (by omega)) hle
  have hrel := relfinrank_frobeniusPullback_succ p hF 1
  rw [heq, IntermediateField.relfinrank_self] at hrel
  exact (Fact.out : p.Prime).ne_one hrel.symm

end PowerBasis

end FunctionField

namespace TauCeti.Place

open FunctionField

section LocalGenerator

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- An element `w ∈ F` is a **local Frobenius generator** at `P` if `w ∈ 𝒪_P`, `w ∉ F_1`, and
`1, w, …, w^{p-1}` spans `𝒪_P` over `𝒪_{P_1}` (so `𝒪_P = ⨁_{j < p} 𝒪_{P_1} · w^j`). -/
def IsLocalFrobeniusGenerator (P : Place K F) (w : F) : Prop :=
  w ∈ P.integers ∧ w ∉ frobeniusPullback K F p 1 ∧
    ∀ z ∈ P.integers, ∃ a : Fin p → frobeniusPullback K F p 1,
      (∀ j, a j ∈ (P.restrictFrob p 1).integers) ∧
      z = ∑ j : Fin p, (a j : F) * w ^ (j : ℕ)

theorem isLocalFrobeniusGenerator_iff (P : Place K F) (w : F) :
    P.IsLocalFrobeniusGenerator p w ↔
      w ∈ P.integers ∧ w ∉ frobeniusPullback K F p 1 ∧
        ∀ z ∈ P.integers, ∃ a : Fin p → frobeniusPullback K F p 1,
          (∀ j, a j ∈ (P.restrictFrob p 1).integers) ∧
          z = ∑ j : Fin p, (a j : F) * w ^ (j : ℕ) :=
  Iff.rfl

theorem IsLocalFrobeniusGenerator.mem_integers {P : Place K F} {w : F}
    (hw : P.IsLocalFrobeniusGenerator p w) : w ∈ P.integers :=
  hw.1

theorem IsLocalFrobeniusGenerator.exists_repr {P : Place K F} {w : F}
    (hw : P.IsLocalFrobeniusGenerator p w) {z : F} (hz : z ∈ P.integers) :
    ∃ a : Fin p → frobeniusPullback K F p 1,
      (∀ j, a j ∈ (P.restrictFrob p 1).integers) ∧
      z = ∑ j : Fin p, (a j : F) * w ^ (j : ℕ) :=
  hw.2.2 z hz

theorem IsLocalFrobeniusGenerator.notMem {P : Place K F} {w : F}
    (hw : P.IsLocalFrobeniusGenerator p w) : w ∉ frobeniusPullback K F p 1 :=
  hw.2.1

/-- Coordinate characterization of `𝒪_P` in the power basis `1, w, …, w^{p-1}` attached to a local
Frobenius generator `w`. -/
theorem IsLocalFrobeniusGenerator.mem_integers_iff_forall_repr_mem
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    {P : Place K F} {w : F} (hw : P.IsLocalFrobeniusGenerator p w) (z : F) :
    z ∈ P.integers ↔
      ∀ j : Fin p, (frobeniusPowerBasis p hF hw.notMem).repr z j ∈
        (P.restrictFrob p 1).integers := by
  let b := frobeniusPowerBasis p hF hw.notMem
  constructor
  · intro hz
    obtain ⟨a, ha, hza⟩ := hw.2.2 z hz
    have hlin : z = b.equivFun.symm a := by
      rw [hza, Basis.equivFun_symm_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [frobeniusPowerBasis_apply, Algebra.smul_def, IntermediateField.algebraMap_apply]
    have ha_eq : b.repr z = b.repr (b.equivFun.symm a) := congrArg b.repr hlin
    intro j
    have hj : (b.repr z) j = a j := by
      simpa [Basis.equivFun] using DFunLike.congr_fun ha_eq j
    rw [hj]
    exact ha j
  · intro ha
    rw [← b.sum_repr z]
    refine Subring.sum_mem _ fun j _ ↦ ?_
    rw [frobeniusPowerBasis_apply, Algebra.smul_def, IntermediateField.algebraMap_apply]
    refine mul_mem ?_ (Subring.pow_mem _ hw.mem_integers (j : ℕ))
    exact (mem_integers_restrict_iff K (frobeniusPullback K F p 1) P (b.repr z j)).mp (ha j)

/-- **Ramified criterion for a local Frobenius generator**: if `e(P | P_1) = p` and `ord_P(w) = 1`,
then `1, w, …, w^{p-1}` is an `𝒪_{P_1}`-basis of `𝒪_P`. -/
theorem isLocalFrobeniusGenerator_of_ramificationIdx_eq_of_ord_eq_one
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    {P : Place K F} (he : ramificationIdx (frobeniusPullback K F p 1) P = p)
    {w : F} (hw : P.ord w = 1) :
    P.IsLocalFrobeniusGenerator p w := by
  set F₁ := frobeniusPullback K F p 1
  set P₁ := P.restrictFrob p 1
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hw_int : w ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hw_not : w ∉ F₁ := fun hwF₁ ↦ by
    have hord := ord_algebraMap_restrict K F₁ P ⟨w, hwF₁⟩
    change P.ord w = (ramificationIdx F₁ P : ℤ) * P₁.ord ⟨w, hwF₁⟩ at hord
    rw [hw, he] at hord
    rcases le_or_gt (P₁.ord ⟨w, hwF₁⟩) 0 with hle | hgt <;> nlinarith
  refine ⟨hw_int, hw_not, fun z hz ↦ ?_⟩
  let b := frobeniusPowerBasis p hF hw_not
  let a : Fin p → F₁ := fun j ↦ b.repr z j
  have hsum : z = ∑ j : Fin p, (a j : F) * w ^ (j : ℕ) := by
    conv_lhs => rw [← b.sum_repr z]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [frobeniusPowerBasis_apply, Algebra.smul_def, IntermediateField.algebraMap_apply]
  refine ⟨a, fun j ↦ ?_, hsum⟩
  by_contra haj
  classical
  let S := Finset.univ.filter fun i : Fin p ↦ a i ≠ 0
  have hj0 : a j ≠ 0 := fun h0 ↦ haj (h0 ▸ zero_mem _)
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩
  let g : Fin p → F := fun i ↦ (a i : F) * w ^ (i : ℕ)
  have hg_ne : ∀ i ∈ S, g i ≠ 0 := fun i hi ↦
    mul_ne_zero (by exact_mod_cast (Finset.mem_filter.mp hi).2) (pow_ne_zero _ hw0)
  have hg_ord : ∀ i ∈ S, P.ord (g i) = (p : ℤ) * P₁.ord (a i) + (i : ℕ) := fun i hi ↦ by
    have hai : (a i : F) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hi).2
    rw [P.ord_mul hai (pow_ne_zero _ hw0), P.ord_pow, hw, mul_one]
    have h1 := ord_algebraMap_restrict K F₁ P (a i)
    rw [he] at h1
    exact congrArg (· + ((i : ℕ) : ℤ)) h1
  obtain ⟨i₀, hi₀S, hi₀_min⟩ := S.exists_min_image (fun i ↦ P.ord (g i)) ⟨j, hjS⟩
  have hlt : ∀ i ∈ S, i ≠ i₀ → P.ord (g i₀) < P.ord (g i) := fun i hi hne ↦ by
    refine lt_of_le_of_ne (hi₀_min i hi) fun heq ↦ hne (Fin.ext ?_)
    rw [hg_ord i₀ hi₀S, hg_ord i hi] at heq
    have hmod := congrArg (· % (p : ℤ)) heq
    rw [Int.mul_add_emod_self_left, Int.mul_add_emod_self_left,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i₀.2),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.2)] at hmod
    exact_mod_cast hmod.symm
  have hz_sum : z = ∑ i ∈ S, g i := by
    rw [hsum]
    exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by
      have hi0 : a i = 0 := by simpa [S] using hiS
      change (a i : F) * w ^ (i : ℕ) = 0
      simp [hi0]).symm
  have hz_ord : P.ord z = P.ord (g i₀) := by
    rw [hz_sum]
    exact P.ord_sum_eq_of_forall_lt hi₀S (hg_ne i₀ hi₀S) hlt
  have hj_neg : P₁.ord (a j) ≤ -1 := by
    by_contra hnn
    exact haj (P₁.mem_integers_iff_ord_nonneg.mpr (by omega))
  have hi₀_le : P.ord (g i₀) ≤ P.ord (g j) := hi₀_min j hjS
  rw [hg_ord j hjS] at hi₀_le
  have hj_lt : ((j : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast j.2
  have hz_lt : P.ord z < 0 := by nlinarith
  rcases eq_or_ne z 0 with rfl | hz0
  · simp at hz_lt
  · have := P.mem_integers_iff_ord_nonneg.mp hz
    omega

/-- Variant of `isLocalFrobeniusGenerator_of_ramificationIdx_eq_of_ord_eq_one` assuming
`f(P | P_1) = 1` and `ord_P(w) = 1`. -/
theorem isLocalFrobeniusGenerator_of_relativeDegree_eq_one_of_ord_eq_one
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    {P : Place K F} (hf : relativeDegree K (frobeniusPullback K F p 1) P = 1)
    {w : F} (hw : P.ord w = 1) :
    P.IsLocalFrobeniusGenerator p w := by
  have _ : FiniteDimensional (frobeniusPullback K F p 1) F :=
    finiteDimensional_frobeniusPullback p hF 1
  have hfund := ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable K
    (frobeniusPullback K F p 1) (isFunctionField_frobeniusPullback p hF 1) P
  rw [hf, mul_one, finrank_frobeniusPullback_one p hF] at hfund
  exact isLocalFrobeniusGenerator_of_ramificationIdx_eq_of_ord_eq_one p hF hfund hw

/-- **Inert criterion for a local Frobenius generator**: if `w ∈ 𝒪_P` and its residue `w̄ ∈ κ(P)`
does not lie in `κ(P_1)`, then `1, w, …, w^{p-1}` is an `𝒪_{P_1}`-basis of `𝒪_P`. -/
theorem isLocalFrobeniusGenerator_of_residue_notMem [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) {P : Place K F} {w : F} (hw : w ∈ P.integers)
    (hres : IsLocalRing.residue P.integers ⟨w, hw⟩ ∉
      Set.range (algebraMap (P.restrictFrob p 1).ResidueField P.ResidueField)) :
    P.IsLocalFrobeniusGenerator p w := by
  set F₁ := frobeniusPullback K F p 1
  set P₁ := P.restrict K F₁
  have hres' : IsLocalRing.residue P.integers ⟨w, hw⟩ ∉
      Set.range (algebraMap P₁.ResidueField P.ResidueField) := hres
  have _ : FiniteDimensional F₁ F := finiteDimensional_frobeniusPullback p hF 1
  have hw_not : w ∉ F₁ := fun hwF₁ ↦ hres'
    ⟨IsLocalRing.residue P₁.integers ⟨⟨w, hwF₁⟩, (mem_integers_restrict_iff K F₁ P _).mpr hw⟩,
      IsLocalRing.ResidueField.algebraMap_residue _⟩
  have hfund := ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable K F₁
    (isFunctionField_frobeniusPullback p hF 1) P
  rw [finrank_frobeniusPullback_one p hF] at hfund
  have hf_ne1 : relativeDegree K F₁ P ≠ 1 := fun hf1 ↦ by
    rw [relativeDegree_def, Algebra.finrank_eq_one_iff_bijective_algebraMap] at hf1
    exact hres' (hf1.2 (IsLocalRing.residue P.integers ⟨w, hw⟩))
  have hf_eq : relativeDegree K F₁ P = p :=
    ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ ⟨ramificationIdx F₁ P, by rw [mul_comm, hfund]⟩)
      |>.resolve_left hf_ne1
  have he_eq : ramificationIdx F₁ P = 1 := by
    rw [hf_eq] at hfund
    exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos (hfund.trans (one_mul p).symm)
  let wbar : P.ResidueField := IsLocalRing.residue P.integers ⟨w, hw⟩
  have hfin_res : Module.finrank P₁.ResidueField P.ResidueField = p :=
    (relativeDegree_def (k := K) (F := F₁) (P' := P)).symm.trans hf_eq
  have _ : FiniteDimensional P₁.ResidueField P.ResidueField :=
    Module.finite_of_finrank_pos (hfin_res.symm ▸ (Fact.out : p.Prime).pos)
  have _ : Module.Free P₁.ResidueField P₁.ResidueField⟮wbar⟯ :=
    .of_basis (Basis.ofVectorSpace P₁.ResidueField _)
  have _ : Module.Free P₁.ResidueField⟮wbar⟯ P.ResidueField :=
    .of_basis (Basis.ofVectorSpace P₁.ResidueField⟮wbar⟯ _)
  have hwbar_top : P₁.ResidueField⟮wbar⟯ = ⊤ := by
    have hmul : Module.finrank P₁.ResidueField P₁.ResidueField⟮wbar⟯ *
        Module.finrank P₁.ResidueField⟮wbar⟯ P.ResidueField = p :=
      (Module.finrank_mul_finrank P₁.ResidueField _ P.ResidueField).trans hfin_res
    have hne1 : Module.finrank P₁.ResidueField P₁.ResidueField⟮wbar⟯ ≠ 1 := fun h1 ↦ by
      have hbot := IntermediateField.finrank_eq_one_iff.mp h1
      have hmem : wbar ∈ (⊥ : IntermediateField P₁.ResidueField P.ResidueField) :=
        hbot ▸ IntermediateField.mem_adjoin_simple_self _ wbar
      exact hres' (IntermediateField.mem_bot.mp hmem)
    rw [((Fact.out : p.Prime).eq_one_or_self_of_dvd _ ⟨_, hmul.symm⟩).resolve_left hne1] at hmul
    exact IntermediateField.finrank_eq_one_iff_eq_top.mp
      (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (hmul.trans (mul_one p).symm))
  let pbRes := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral wbar) hwbar_top
  let bRes : Basis (Fin p) P₁.ResidueField P.ResidueField :=
    pbRes.basis.reindex (finCongr (pbRes.finrank.symm.trans hfin_res))
  have hbRes (j : Fin p) : bRes j = wbar ^ (j : ℕ) := by simp [bRes, pbRes]
  refine ⟨hw, hw_not, fun z hz ↦ ?_⟩
  let b := frobeniusPowerBasis p hF hw_not
  let a : Fin p → F₁ := fun j ↦ b.repr z j
  have hsum : z = ∑ j : Fin p, (a j : F) * w ^ (j : ℕ) := by
    conv_lhs => rw [← b.sum_repr z]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [frobeniusPowerBasis_apply, Algebra.smul_def, IntermediateField.algebraMap_apply]
  refine ⟨a, fun j ↦ ?_, hsum⟩
  change a j ∈ P₁.integers
  by_contra haj
  classical
  let S := Finset.univ.filter fun i : Fin p ↦ a i ≠ 0
  have hj0 : a j ≠ 0 := fun h0 ↦ haj (h0 ▸ zero_mem _)
  obtain ⟨i₀, hi₀S, hi₀_min⟩ := S.exists_min_image (fun i ↦ P₁.ord (a i))
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩⟩
  set m := P₁.ord (a i₀)
  have hm_neg : m < 0 := by
    have hle := hi₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩)
    by_contra hnn
    exact haj (P₁.mem_integers_iff_ord_nonneg.mpr (by omega))
  obtain ⟨s, hs0, hs_ord⟩ := P₁.exists_ne_zero_ord_eq (-m)
  have hsa_int (i : Fin p) : s * a i ∈ P₁.integers := by
    rcases eq_or_ne (a i) 0 with hai | hai
    · simp [hai]
    · rw [P₁.mem_integers_iff_ord_nonneg, P₁.ord_mul hs0 hai, hs_ord]
      have := hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩)
      omega
  have hs_pos : 0 < P.ord (s : F) := by
    have h1 := ord_algebraMap_restrict K F₁ P s
    change P.ord (s : F) = (ramificationIdx F₁ P : ℤ) * P₁.ord s at h1
    rw [he_eq, Nat.cast_one, one_mul, hs_ord] at h1
    omega
  have hsF_int : (s : F) ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hs_pos.le
  have hsF0 : (s : F) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hs0
  have hsz_int : (s : F) * z ∈ P.integers := mul_mem hsF_int hz
  have hsz_res : IsLocalRing.residue P.integers ⟨(s : F) * z, hsz_int⟩ = 0 := by
    have hmul_int : (⟨(s : F) * z, hsz_int⟩ : P.integers) = ⟨(s : F), hsF_int⟩ * ⟨z, hz⟩ := rfl
    rw [hmul_int, map_mul, (P.residue_eq_zero_iff_ord_pos hsF0).mpr hs_pos, zero_mul]
  have hsz_eq : (⟨(s : F) * z, hsz_int⟩ : P.integers) =
      ∑ i : Fin p, (⟨((s * a i : F₁) : F),
          (mem_integers_restrict_iff K F₁ P _).mp (hsa_int i)⟩ : P.integers) *
        ⟨w, hw⟩ ^ (i : ℕ) := by
    apply Subtype.ext
    push_cast
    rw [hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsz_eq, map_sum] at hsz_res
  have hlin : ∑ i : Fin p,
      IsLocalRing.residue P₁.integers ⟨s * a i, hsa_int i⟩ • bRes i = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hsz_res
    rw [hbRes, Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_residue, map_mul, map_pow]
    rfl
  have hi₀_res0 : IsLocalRing.residue P₁.integers ⟨s * a i₀, hsa_int i₀⟩ = 0 :=
    linearIndependent_iff'.mp bRes.linearIndependent Finset.univ _ hlin i₀ (Finset.mem_univ i₀)
  have hai₀ : a i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  have hord0 : P₁.ord (s * a i₀) = 0 := by
    rw [P₁.ord_mul hs0 hai₀, hs_ord]
    change -m + m = 0; ring
  have hpos0 : 0 < P₁.ord (s * a i₀) :=
    (P₁.residue_eq_zero_iff_ord_pos (f := ⟨s * a i₀, hsa_int i₀⟩)
      (mul_ne_zero hs0 hai₀)).mp hi₀_res0
  omega

/-- **Existence of a local Frobenius generator at every place**: for every place `P` of a
geometrically reduced function field `F / K` in prime characteristic `p`, there exists `w ∈ F`
such that `𝒪_P = ⨁_{j < p} 𝒪_{P_1} · w^j`. -/
theorem exists_isLocalFrobeniusGenerator [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (P : Place K F) :
    ∃ w : F, P.IsLocalFrobeniusGenerator p w := by
  set F₁ := frobeniusPullback K F p 1
  have _ : FiniteDimensional F₁ F := finiteDimensional_frobeniusPullback p hF 1
  have hfund := ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable K F₁
    (isFunctionField_frobeniusPullback p hF 1) P
  rw [finrank_frobeniusPullback_one p hF] at hfund
  have hdvd : relativeDegree K F₁ P ∣ p :=
    ⟨ramificationIdx F₁ P, by rw [mul_comm, hfund]⟩
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with hf1 | hfp
  · obtain ⟨w, hw⟩ := P.ord_surjective 1
    exact ⟨w, isLocalFrobeniusGenerator_of_relativeDegree_eq_one_of_ord_eq_one p hF hf1 hw⟩
  · have hnot_surj : ¬ Function.Surjective
        (algebraMap (P.restrict K F₁).ResidueField P.ResidueField) := by
      intro hsurj
      have hbij : Function.Bijective
          (algebraMap (P.restrict K F₁).ResidueField P.ResidueField) :=
        ⟨RingHom.injective _, hsurj⟩
      have h1 : relativeDegree K F₁ P = 1 := by
        rw [relativeDegree_def, Algebra.finrank_eq_one_iff_bijective_algebraMap]
        exact hbij
      exact (Fact.out : p.Prime).ne_one (hfp.symm.trans h1)
    rw [Function.Surjective, not_forall] at hnot_surj
    obtain ⟨ξ, hξ⟩ := hnot_surj
    obtain ⟨⟨w, hw⟩, rfl⟩ := IsLocalRing.residue_surjective ξ
    refine ⟨w, isLocalFrobeniusGenerator_of_residue_notMem p hF hw ?_⟩
    rintro ⟨c, hc⟩
    exact hξ ⟨c, hc⟩

end LocalGenerator

end TauCeti.Place
