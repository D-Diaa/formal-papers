module

public import PaperLib.NumberTheory.QuadraticOrder.MultiplierOrder
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber

import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
import TauCeti.NumberTheory.BinaryQuadraticForm.Stabilizer
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Examples

/-!
# Ideal Class Monoid Stratification, Gauss Correspondence, and Hurwitz Class Numbers

This module classifies multiplier orders of fractional ideals over $\mathcal{O}_f = \mathbb{Z} +
f \mathcal{O}_K$ in a quadratic number field $K$, constructs the scalar-forgetting multiplicative
embeddings $\mathrm{Pic}(\mathcal{O}') \hookrightarrow \mathrm{ICM}(\mathcal{O})$ onto conductor
strata, establishes the disjoint-union overorder stratification and cardinality formulas for
$\mathrm{ICM}(\mathcal{O})$ and $\mathrm{ICM}(\mathcal{O}_f)$, and deduces the Gauss correspondence,
proper automorphism count, and Hurwitz class number formula over the divisor lattice of overorders.

## Main declarations

- `TauCeti.GlobalNumberFields.NumberFieldOrder.existsUnique_divisor_multiplierOrder`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.restrictNonzeroFractionalIdeals`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.picToIdealClassMonoid`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.idealClassMonoidEquivSigmaPicOverorders`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.idealClassMonoidIntAddMulOrderEquivSigmaPic`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.finite_idealClassMonoid_of_finrank_eq_two`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.card_idealClassMonoid_eq_sum_overorders`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.card_idealClassMonoid_intAddMulOrder`,
  `NumberFieldOrder.card_idealClassMonoid_intAddMulOrder_eq_sum_divisors`:
  overorder stratification and cardinality formulas for $\mathrm{ICM}(\mathcal{O})$ and
  $\mathrm{ICM}(\mathcal{O}_f)$.
- `TauCeti.BinaryQuadraticForm.posDefProperClassEquivPicIntAddMulOrderOfSqrt`,
  `TauCeti.BinaryQuadraticForm.posDefProperClassEquivPicIntAddMulOrder`,
  `TauCeti.BinaryQuadraticForm.stabilizerMulEquivUnitsIntAddMulOrderOfSqrt`,
  `TauCeti.BinaryQuadraticForm.stabilizerMulEquivUnitsIntAddMulOrder`,
  `TauCeti.BinaryQuadraticForm.card_stabilizer_eq_card_units_intAddMulOrder`,
  `TauCeti.BinaryQuadraticForm.card_units_intAddMulOrder_of_discr_neg`,
  `TauCeti.BinaryQuadraticForm.hurwitzClassNumber_eq_sum_divisors_pic_div_units`,
  `TauCeti.BinaryQuadraticForm.hurwitzClassNumber_mul_natAbs_discr`: Gauss correspondence, proper
  automorphism group isomorphism, and Hurwitz class number overorder formula.
-/

public section
noncomputable section

open FractionalIdeal
open scoped _root_.NumberField MatrixGroups nonZeroDivisors

/-! ### 1. Multiplier Overorder Classification and Ideal Class Monoid Stratification -/

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

section Stratification

variable {K : Type*} [Field K] [NumberField K]

/-- For every nonzero fractional $\mathcal{O}_f$-ideal $I$ in a quadratic number field $K$, there
is a unique positive divisor $d \mid f$ such that $\mathcal{O}(I) = \mathcal{O}_d$. -/
theorem existsUnique_divisor_multiplierOrder (hK : Module.finrank ℚ K = 2) {f : ℕ} [NeZero f]
    {I : FractionalIdeal (intAddMulOrder K f).toSubalgebra⁰ K} (hI : I ≠ 0) :
    ∃! d : {d // d ∈ f.divisors},
      (intAddMulOrder K f).multiplierOrder I hI = intAddMulOrder K d.1 := by
  let M := (intAddMulOrder K f).multiplierOrder I hI
  have hdvd : M.index ∣ f := by
    have h1 := index_dvd_index_of_le ((intAddMulOrder K f).le_multiplierOrder I hI)
    rwa [index_intAddMulOrder, hK, pow_one] at h1
  exact ⟨⟨M.index, Nat.mem_divisors.mpr ⟨hdvd, NeZero.ne f⟩⟩, eq_intAddMulOrder_index hK M,
    fun _ hMeq ↦ Subtype.ext ((eq_intAddMulOrder_iff hK).mp hMeq).symm⟩

/-- Action of scalar restriction along $\mathcal{O} \subseteq \mathcal{O}'$ on nonzero fractional
ideals, preserving ideal multiplication. -/
def restrictNonzeroFractionalIdeals {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) :
    O'.nonzeroFractionalIdeals →ₙ* O.nonzeroFractionalIdeals where
  toFun J := ⟨restrictFractionalIdeal h J.1, mem_nonZeroDivisors_of_ne_zero
    ((restrictFractionalIdeal_eq_zero_iff h).not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp J.2))⟩
  map_mul' J₁ J₂ := Subtype.ext (map_mul (restrictFractionalIdeal h) J₁.1 J₂.1)

/-- The underlying fractional ideal of `restrictNonzeroFractionalIdeals h J` is
`restrictFractionalIdeal h J.1`. -/
@[simp] theorem coe_restrictNonzeroFractionalIdeals {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) (J : O'.nonzeroFractionalIdeals) :
    (restrictNonzeroFractionalIdeals h J : FractionalIdeal O.toSubalgebra⁰ K) =
      restrictFractionalIdeal h J.1 := by rfl

private theorem mk_restrictNonzero_eq_of_mkPic_eq {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) {J₁ J₂ : O'.invertibleProperFractionalIdeals}
    (heq : O'.mkPic J₁ = O'.mkPic J₂) :
    IdealClassMonoid.mk O
      (restrictNonzeroFractionalIdeals h ⟨J₁.1, J₁.isUnit.mem_nonZeroDivisors⟩) =
    IdealClassMonoid.mk O
      (restrictNonzeroFractionalIdeals h ⟨J₂.1, J₂.isUnit.mem_nonZeroDivisors⟩) := by
  have hquot : O'.mkPic (J₁ * J₂⁻¹) = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
  obtain ⟨x, hx⟩ := ClassGroup.mk_eq_one_iff_exists.mp hquot
  have hJ₁ : J₁ = toPrincipalIdeal O'.toSubalgebra K x * J₂ := by rw [hx, inv_mul_cancel_right]
  refine (IdealClassMonoid.mk_eq_mk_iff O).mpr ⟨x⁻¹, ?_⟩
  rw [coe_restrictNonzeroFractionalIdeals, coe_restrictNonzeroFractionalIdeals,
    ← restrictFractionalIdeal_spanSingleton_mul]
  apply congrArg (restrictFractionalIdeal h)
  change spanSingleton O'.toSubalgebra⁰ ((x⁻¹ : Kˣ) : K) * J₁.1 = J₂.1
  have hval := congrArg (fun z : O'.invertibleProperFractionalIdeals ↦
    (z : FractionalIdeal O'.toSubalgebra⁰ K)) hJ₁
  simp only [Units.val_mul, coe_toPrincipalIdeal] at hval
  rw [hval, spanSingleton_inv_mul_cancel_left]

/-- Canonical multiplicative embedding $\iota_{\mathcal{O}, \mathcal{O}'} :
\mathrm{Pic}(\mathcal{O}') \hookrightarrow \mathrm{ICM}(\mathcal{O})$ induced by forgetting scalar
action along an order inclusion $\mathcal{O} \subseteq \mathcal{O}'$. -/
def picToIdealClassMonoid {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) : Pic O' →ₙ* IdealClassMonoid O where
  toFun c :=
    let J := Function.surjInv O'.mkPic_surjective c
    IdealClassMonoid.mk O (restrictNonzeroFractionalIdeals h ⟨J.1, J.isUnit.mem_nonZeroDivisors⟩)
  map_mul' c₁ c₂ := by
    obtain ⟨J₁, rfl⟩ := O'.mkPic_surjective c₁; obtain ⟨J₂, rfl⟩ := O'.mkPic_surjective c₂
    have h₁ := mk_restrictNonzero_eq_of_mkPic_eq h
      (Function.surjInv_eq O'.mkPic_surjective (O'.mkPic J₁))
    have h₂ := mk_restrictNonzero_eq_of_mkPic_eq h
      (Function.surjInv_eq O'.mkPic_surjective (O'.mkPic J₂))
    have h₁₂ := mk_restrictNonzero_eq_of_mkPic_eq h
      (Function.surjInv_eq O'.mkPic_surjective (O'.mkPic (J₁ * J₂)))
    dsimp only
    rw [← map_mul O'.mkPic, h₁, h₂, h₁₂, ← map_mul (IdealClassMonoid.mk O),
      ← map_mul (restrictNonzeroFractionalIdeals h)]; rfl

/-- Evaluating `picToIdealClassMonoid h` on the Picard class of an invertible $\mathcal{O}'$-ideal
$J$ yields the class of its scalar restriction to $\mathcal{O}$. -/
@[simp] theorem picToIdealClassMonoid_mkPic {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) (J : O'.invertibleProperFractionalIdeals) :
    picToIdealClassMonoid h (O'.mkPic J) =
      IdealClassMonoid.mk O ⟨restrictFractionalIdeal h J.1, mem_nonZeroDivisors_of_ne_zero
        ((restrictFractionalIdeal_eq_zero_iff h).not.mpr J.isUnit.ne_zero)⟩ :=
  mk_restrictNonzero_eq_of_mkPic_eq h (Function.surjInv_eq O'.mkPic_surjective (O'.mkPic J))

/-- Along the reflexive inclusion $\mathcal{O} \subseteq \mathcal{O}$, `picToIdealClassMonoid`
agrees with the canonical embedding `IdealClassMonoid.picEquivUnits O`. -/
@[simp] theorem picToIdealClassMonoid_refl (O : NumberFieldOrder K) (c : Pic O) :
    picToIdealClassMonoid (le_refl O.toSubalgebra) c =
      (IdealClassMonoid.picEquivUnits O c : IdealClassMonoid O) := by
  obtain ⟨J, rfl⟩ := O.mkPic_surjective c
  rw [picToIdealClassMonoid_mkPic, IdealClassMonoid.picEquivUnits_mkPic,
    IdealClassMonoid.coe_unitsMk]
  exact congrArg (IdealClassMonoid.mk O) (Subtype.ext (SetLike.ext fun _ ↦
    mem_restrictFractionalIdeal_iff (le_refl O.toSubalgebra) J.1))

/-- `picToIdealClassMonoid h 1` evaluates to $[\mathcal{O}'] \in \mathrm{ICM}(\mathcal{O})$. -/
theorem picToIdealClassMonoid_one {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) :
    picToIdealClassMonoid h 1 =
      IdealClassMonoid.mk O ⟨restrictFractionalIdeal h 1, mem_nonZeroDivisors_of_ne_zero
        ((restrictFractionalIdeal_eq_zero_iff h).not.mpr one_ne_zero)⟩ := by
  rw [← map_one O'.mkPic, picToIdealClassMonoid_mkPic]; rfl

/-- `picToIdealClassMonoid h 1` is an idempotent element of $\mathrm{ICM}(\mathcal{O})$. -/
theorem isIdempotentElem_picToIdealClassMonoid_one {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) : IsIdempotentElem (picToIdealClassMonoid h 1) := by
  rw [IsIdempotentElem, ← map_mul, one_mul]

/-- For any inclusion of orders $\mathcal{O} \subseteq \mathcal{O}'$, `picToIdealClassMonoid h` is
injective. -/
theorem picToIdealClassMonoid_injective {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) : Function.Injective (picToIdealClassMonoid h) := by
  intro c₁ c₂ heq
  obtain ⟨J₁, rfl⟩ := O'.mkPic_surjective c₁; obtain ⟨J₂, rfl⟩ := O'.mkPic_surjective c₂
  rw [picToIdealClassMonoid_mkPic, picToIdealClassMonoid_mkPic,
    IdealClassMonoid.mk_eq_mk_iff O] at heq
  obtain ⟨x, hx⟩ := heq
  change spanSingleton O.toSubalgebra⁰ (x : K) * restrictFractionalIdeal h J₁.1 =
    restrictFractionalIdeal h J₂.1 at hx
  rw [← restrictFractionalIdeal_spanSingleton_mul] at hx
  have hu : toPrincipalIdeal O'.toSubalgebra K x * J₁ = J₂ := by
    ext : 1; rw [Units.val_mul, coe_toPrincipalIdeal]; exact restrictFractionalIdeal_injective h hx
  rw [← hu, map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul]

/-- Every class in the image of `picToIdealClassMonoid h` has multiplier order $\mathcal{O}'$. -/
@[simp] theorem multiplierOrder_picToIdealClassMonoid {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) (c : Pic O') :
    (picToIdealClassMonoid h c).multiplierOrder = O' := by
  obtain ⟨J, rfl⟩ := O'.mkPic_surjective c
  rw [picToIdealClassMonoid_mkPic, IdealClassMonoid.multiplierOrder_mk,
    multiplierOrder_restrictFractionalIdeal h J.1 J.isUnit.ne_zero, O'.multiplierOrder_eq_self_iff]
  exact O'.invertible_isProper J

/-- Every class in the image of `picToIdealClassMonoid h` has multiplier ring $\mathcal{O}'$. -/
@[simp] theorem multiplierRing_picToIdealClassMonoid {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) (c : Pic O') :
    (picToIdealClassMonoid h c).multiplierRing = O'.toSubalgebra.toSubring := by
  rw [← IdealClassMonoid.multiplierOrder_eq_iff_multiplierRing_eq,
    multiplierOrder_picToIdealClassMonoid]

/-- In a quadratic number field $K$, the image of `picToIdealClassMonoid h` is the exact conductor
stratum $\{c \in \mathrm{ICM}(\mathcal{O}) \mid \mathcal{O}(c) = \mathcal{O}'\}$. -/
theorem range_picToIdealClassMonoid_of_finrank_eq_two (hK : Module.finrank ℚ K = 2)
    {O O' : NumberFieldOrder K} (h : O.toSubalgebra ≤ O'.toSubalgebra) :
    Set.range (picToIdealClassMonoid h) =
      {c : IdealClassMonoid O | c.multiplierOrder = O'} := by
  ext c; rw [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ multiplierOrder_picToIdealClassMonoid h p, fun hc ↦ ?_⟩
  induction c using IdealClassMonoid.induction_on with
  | h I =>
    rw [IdealClassMonoid.multiplierOrder_mk] at hc
    have hO'_eq : O'.toSubalgebra.toSubring = O.multiplierRing I.1 := by
      rw [← hc, O.toSubring_toSubalgebra_multiplierOrder]
    set J := (Hom.ofLE h).mapFractionalIdeal I.1
    have hcoe : (J : Set K) = (I.1 : Set K) :=
      (coe_mapFractionalIdeal_ofLE_eq_iff h I.1).mpr hO'_eq.le
    have hprop : O'.IsProperFractionalIdeal J := by
      rw [isProperFractionalIdeal_def, hO'_eq]; ext x
      rw [O'.mem_multiplierRing_iff, O.mem_multiplierRing_iff]
      refine ⟨fun hx y hy ↦ ?_, fun hx y hy ↦ ?_⟩
      · have hy' : y ∈ J := by rwa [← SetLike.mem_coe, hcoe]
        have hxy := hx y hy'; rwa [← SetLike.mem_coe, hcoe] at hxy
      · rw [← SetLike.mem_coe, hcoe] at hy ⊢; exact hx y hy
    have hunit : IsUnit J := hprop.isUnit_of_finrank_eq_two hK
    refine ⟨O'.mkPic hunit.unit, ?_⟩
    rw [picToIdealClassMonoid_mkPic]; refine congrArg (IdealClassMonoid.mk O) (Subtype.ext ?_)
    change restrictFractionalIdeal h hunit.unit.val = I.1
    rw [hunit.unit_spec]; exact restrictFractionalIdeal_mapFractionalIdeal_ofLE h hO'_eq.le

/-- Naturality of `picToIdealClassMonoid` under Galois conjugation in a quadratic field $K$. -/
@[simp] theorem conj_picToIdealClassMonoid (hK : Module.finrank ℚ K = 2)
    {O O' : NumberFieldOrder K} (h : O.toSubalgebra ≤ O'.toSubalgebra)
    (σ : K ≃ₐ[ℚ] K) (c : Pic O') :
    IdealClassMonoid.conj hK O σ (picToIdealClassMonoid h c) =
      picToIdealClassMonoid h (picConj hK O' σ c) := by
  obtain ⟨J, rfl⟩ := O'.mkPic_surjective c
  rw [picToIdealClassMonoid_mkPic, IdealClassMonoid.conj_mk, picConj_mkPic,
    picToIdealClassMonoid_mkPic]
  refine congrArg (IdealClassMonoid.mk O) (Subtype.ext (SetLike.ext fun x ↦ ?_))
  rw [Hom.coe_mapNonzeroFractionalIdeals, ← fractionalIdealConj_def, mem_fractionalIdealConj_iff,
    mem_restrictFractionalIdeal_iff, mem_restrictFractionalIdeal_iff, Hom.coe_mapInvertible,
    ← fractionalIdealConj_def, mem_fractionalIdealConj_iff]

/-- On each overorder stratum, nontrivial Galois conjugation acts by Picard group inversion. -/
theorem conj_picToIdealClassMonoid_of_ne_one (hK : Module.finrank ℚ K = 2)
    {O O' : NumberFieldOrder K} (h : O.toSubalgebra ≤ O'.toSubalgebra)
    {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) (c : Pic O') :
    IdealClassMonoid.conj hK O σ (picToIdealClassMonoid h c) =
      picToIdealClassMonoid h c⁻¹ := by
  rw [conj_picToIdealClassMonoid, picConj_apply_eq_inv hK O' hσ]

/-- Explicit bijection between the disjoint union of Picard groups of overorders of $\mathcal{O}$
and the ideal class monoid $\mathrm{ICM}(\mathcal{O})$ in a quadratic number field $K$. -/
def idealClassMonoidEquivSigmaPicOverorders (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) :
    (Σ O' : {O' : NumberFieldOrder K // O ≤ O'}, Pic O'.1) ≃ IdealClassMonoid O :=
  Equiv.ofBijective (fun s ↦ picToIdealClassMonoid s.1.2 s.2)
    ⟨fun s₁ s₂ heq ↦ by
      have hO : s₁.1 = s₂.1 := Subtype.ext <|
        (multiplierOrder_picToIdealClassMonoid s₁.1.2 s₁.2).symm.trans
          ((congrArg IdealClassMonoid.multiplierOrder heq).trans
            (multiplierOrder_picToIdealClassMonoid s₂.1.2 s₂.2))
      rcases s₁ with ⟨O₁, c₁⟩; rcases s₂ with ⟨O₂, c₂⟩
      dsimp only at hO heq; subst hO
      exact Sigma.ext rfl (heq_of_eq (picToIdealClassMonoid_injective O₁.2 heq)),
    fun c ↦ by
      let O' : {O' : NumberFieldOrder K // O ≤ O'} := ⟨c.multiplierOrder, c.le_multiplierOrder⟩
      obtain ⟨p, hp⟩ : c ∈ Set.range (picToIdealClassMonoid O'.2) := by
        rw [range_picToIdealClassMonoid_of_finrank_eq_two hK O'.2]; rfl
      exact ⟨⟨O', p⟩, hp⟩⟩

/-- Forward evaluation of `idealClassMonoidEquivSigmaPicOverorders` is `picToIdealClassMonoid`. -/
@[simp] theorem idealClassMonoidEquivSigmaPicOverorders_apply (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) (s : Σ O' : {O' : NumberFieldOrder K // O ≤ O'}, Pic O'.1) :
    idealClassMonoidEquivSigmaPicOverorders hK O s = picToIdealClassMonoid s.1.2 s.2 := by rfl

/-- The overorder component of `(idealClassMonoidEquivSigmaPicOverorders hK O).symm c` is the
multiplier order `c.multiplierOrder`. -/
@[simp] theorem fst_idealClassMonoidEquivSigmaPicOverorders_symm_apply
    (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K) (c : IdealClassMonoid O) :
    ((idealClassMonoidEquivSigmaPicOverorders hK O).symm c).1.1 = c.multiplierOrder := by
  conv_rhs => rw [← (idealClassMonoidEquivSigmaPicOverorders hK O).apply_symm_apply c]
  rw [idealClassMonoidEquivSigmaPicOverorders_apply, multiplierOrder_picToIdealClassMonoid]

/-- Re-embedding the Picard component of `(idealClassMonoidEquivSigmaPicOverorders hK O).symm c`
recovers `c`. -/
@[simp] theorem picToIdealClassMonoid_snd_idealClassMonoidEquivSigmaPicOverorders_symm_apply
    (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K) (c : IdealClassMonoid O) :
    picToIdealClassMonoid ((idealClassMonoidEquivSigmaPicOverorders hK O).symm c).1.2
      ((idealClassMonoidEquivSigmaPicOverorders hK O).symm c).2 = c :=
  (idealClassMonoidEquivSigmaPicOverorders hK O).apply_symm_apply c

/-- Divisor-indexed stratification bijection: in a quadratic number field $K$,
$\mathrm{ICM}(\mathcal{O}_f) \simeq \bigsqcup_{d \mid f} \mathrm{Pic}(\mathcal{O}_d)$. -/
def idealClassMonoidIntAddMulOrderEquivSigmaPic (hK : Module.finrank ℚ K = 2)
    (f : ℕ) [NeZero f] :
    (Σ d : {d // d ∈ f.divisors}, Pic (intAddMulOrder K d.1)) ≃
      IdealClassMonoid (intAddMulOrder K f) :=
  have hidx : (intAddMulOrder K f).index = f := by rw [index_intAddMulOrder, hK, pow_one]
  let eDiv : {d // d ∈ f.divisors} ≃ {O' : NumberFieldOrder K // intAddMulOrder K f ≤ O'} :=
    { toFun d := ⟨intAddMulOrder K d.1,
        (intAddMulOrder_le_intAddMulOrder_iff (K := K) (by omega)).mpr
          (Nat.dvd_of_mem_divisors d.2)⟩
      invFun O' := ⟨O'.1.index, Nat.mem_divisors.mpr
        ⟨by have hdvd := index_dvd_index_of_le O'.2; rwa [hidx] at hdvd, NeZero.ne f⟩⟩
      left_inv d := Subtype.ext <| by
        change (intAddMulOrder K d.1).index = d.1; rw [index_intAddMulOrder, hK, pow_one]
      right_inv O' := Subtype.ext (eq_intAddMulOrder_index hK O'.1).symm }
  (Equiv.sigmaCongr eDiv (fun _ ↦ Equiv.refl _)).trans
    (idealClassMonoidEquivSigmaPicOverorders hK (intAddMulOrder K f))

/-- Forward evaluation of `idealClassMonoidIntAddMulOrderEquivSigmaPic` embeds `c` via
`picToIdealClassMonoid`. -/
@[simp] theorem idealClassMonoidIntAddMulOrderEquivSigmaPic_apply (hK : Module.finrank ℚ K = 2)
    (f : ℕ) [NeZero f] (d : {d // d ∈ f.divisors}) (c : Pic (intAddMulOrder K d.1)) :
    idealClassMonoidIntAddMulOrderEquivSigmaPic hK f ⟨d, c⟩ =
      picToIdealClassMonoid
        ((intAddMulOrder_le_intAddMulOrder_iff (K := K) (by omega)).mpr
          (Nat.dvd_of_mem_divisors d.2)) c := by rfl

/-- The divisor component of `(idealClassMonoidIntAddMulOrderEquivSigmaPic hK f).symm c` is the
index of `c.multiplierOrder`. -/
@[simp] theorem fst_idealClassMonoidIntAddMulOrderEquivSigmaPic_symm_apply
    (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f]
    (c : IdealClassMonoid (intAddMulOrder K f)) :
    ((idealClassMonoidIntAddMulOrderEquivSigmaPic hK f).symm c).1.1 = c.multiplierOrder.index := by
  change ((idealClassMonoidEquivSigmaPicOverorders hK (intAddMulOrder K f)).symm c).1.1.index =
    c.multiplierOrder.index
  rw [fst_idealClassMonoidEquivSigmaPicOverorders_symm_apply]

/-- Finiteness of $\mathrm{ICM}(\mathcal{O})$ for every order $\mathcal{O}$ in a quadratic field. -/
theorem finite_idealClassMonoid_of_finrank_eq_two (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) : Finite (IdealClassMonoid O) :=
  have : Finite {O' : NumberFieldOrder K // O ≤ O'} := finite_overorders hK O
  Finite.of_equiv _ (idealClassMonoidEquivSigmaPicOverorders hK O)

/-- Overorder stratification cardinality formula: $|\mathrm{ICM}(\mathcal{O})| =
\sum_{\mathcal{O} \subseteq \mathcal{O}'} |\mathrm{Pic}(\mathcal{O}')|$. -/
theorem card_idealClassMonoid_eq_sum_overorders (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) [Fintype {O' : NumberFieldOrder K // O ≤ O'}] :
    Nat.card (IdealClassMonoid O) =
      ∑ O' : {O' : NumberFieldOrder K // O ≤ O'}, Nat.card (Pic O'.1) :=
  (Nat.card_congr (idealClassMonoidEquivSigmaPicOverorders hK O).symm).trans Nat.card_sigma

/-- Divisor-sum cardinality formula for the ideal class monoid: in a quadratic number field $K$,
$|\mathrm{ICM}(\mathcal{O}_f)| = \sum_{d \mid f} |\mathrm{Pic}(\mathcal{O}_d)|$. -/
theorem card_idealClassMonoid_intAddMulOrder (hK : Module.finrank ℚ K = 2)
    (f : ℕ) [NeZero f] :
    Nat.card (IdealClassMonoid (intAddMulOrder K f)) =
      ∑ d ∈ f.divisors.attach, Nat.card (Pic (intAddMulOrder K d.1)) :=
  (Nat.card_congr (idealClassMonoidIntAddMulOrderEquivSigmaPic hK f).symm).trans Nat.card_sigma

/-- Unattached divisor-sum formulation of `card_idealClassMonoid_intAddMulOrder`. -/
theorem card_idealClassMonoid_intAddMulOrder_eq_sum_divisors (hK : Module.finrank ℚ K = 2)
    (f : ℕ) [NeZero f] :
    Nat.card (IdealClassMonoid (intAddMulOrder K f)) =
      ∑ d ∈ f.divisors,
        if hd : d = 0 then 0
        else let _ : NeZero d := ⟨hd⟩; Nat.card (Pic (intAddMulOrder K d)) := by
  rw [card_idealClassMonoid_intAddMulOrder hK f, ← Finset.sum_attach f.divisors]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs with hd
  · exact absurd hd (Nat.pos_of_mem_divisors d.2).ne'
  · rfl

end Stratification

end TauCeti.GlobalNumberFields.NumberFieldOrder

/-! ### 2. Gauss Correspondence, Proper Automorphisms, and Hurwitz Class Number Formula -/

namespace TauCeti.BinaryQuadraticForm

open GlobalNumberFields

section ImaginaryQuadraticOrders

variable {K : Type*} [Field K] [NumberField K]

private def toSubalgebraEquivIntAddMulOrderOfSqrt (hK : Module.finrank ℚ K = 2)
    {δ : K} (hδ : δ ^ 2 = _root_.NumberField.discr K) (d : ℕ) [NeZero d]
    {Δ : ℤ} (hΔ : Δ = (d : ℤ) ^ 2 * _root_.NumberField.discr K)
    (hΔ4 : Δ % 4 = 0 ∨ Δ % 4 = 1) [Fact (¬ IsSquare Δ)] :
    QuadraticOrder.toSubalgebra Δ hΔ4 ≃+* (intAddMulOrder K d).toSubalgebra :=
  have hdδ : ((d : K) * δ) ^ 2 = (Δ : K) := by rw [mul_pow, hδ, hΔ]; push_cast; ring
  have hord : QuadraticOrder.numberFieldOrderOfSqrt Δ hΔ4 ((d : K) * δ) hdδ hK =
      intAddMulOrder K d :=
    QuadraticOrder.numberFieldOrderOfSqrt_eq_intAddMulOrder hK hΔ4 hΔ _ hdδ
  ((QuadraticOrder.equivNumberFieldOrderOfSqrt Δ hΔ4 ((d : K) * δ) hdδ hK).trans
    (Subalgebra.equivOfEq _ _ (congrArg NumberFieldOrder.toSubalgebra hord))).toRingEquiv

/-- For any imaginary quadratic number field $K$ of fundamental discriminant $D_0 < 0$ and any
positive integer $d \ge 1$ with $-n = d^2 D_0$, given a square root $\delta \in K$ of $D_0$,
`PosDefProperClass n` is in explicit bijection with $\mathrm{Pic}(\mathcal{O}_d)$. -/
def posDefProperClassEquivPicIntAddMulOrderOfSqrt (hK : Module.finrank ℚ K = 2)
    {δ : K} (hδ : δ ^ 2 = _root_.NumberField.discr K)
    (d : ℕ) [NeZero d] {n : ℕ} (hn : (d : ℤ) ^ 2 * _root_.NumberField.discr K = -(n : ℤ)) :
    have : NeZero n := ⟨by
      rintro rfl; exact mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne d)))
        (_root_.NumberField.discr_ne_zero K) (by simpa using hn)⟩
    PosDefProperClass n ≃ Pic (intAddMulOrder K d) := by
  have : NeZero n := ⟨by
    rintro rfl; exact mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne d)))
      (_root_.NumberField.discr_ne_zero K) (by simpa using hn)⟩
  have hn4 : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1 :=
    hn ▸ (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK).isQuadraticDiscr.sq_mul (d : ℤ)
  let eRing : (QuadraticOrder.numberFieldOrder (-n : ℤ) hn4).toSubalgebra ≃+*
      (intAddMulOrder K d).toSubalgebra :=
    (Subalgebra.equivOfEq _ _
      (QuadraticOrder.numberFieldOrder_toSubalgebra (-n : ℤ) hn4)).toRingEquiv.trans
      (toSubalgebraEquivIntAddMulOrderOfSqrt hK hδ d hn.symm hn4)
  exact (posDefProperClassEquivPic n hn4).trans (ClassGroup.mulEquiv eRing).toEquiv

/-- Intrinsic Gauss correspondence for imaginary quadratic orders: for any imaginary quadratic
number field $K$ and $d \ge 1$ with $-n = d^2 \mathrm{disc}(K)$, `PosDefProperClass n` is in
bijection with $\mathrm{Pic}(\mathcal{O}_d)$. -/
def posDefProperClassEquivPicIntAddMulOrder (hK : Module.finrank ℚ K = 2)
    (d : ℕ) [NeZero d] {n : ℕ} (hn : (d : ℤ) ^ 2 * _root_.NumberField.discr K = -(n : ℤ)) :
    have : NeZero n := ⟨by
      rintro rfl; exact mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne d)))
        (_root_.NumberField.discr_ne_zero K) (by simpa using hn)⟩
    PosDefProperClass n ≃ Pic (intAddMulOrder K d) :=
  posDefProperClassEquivPicIntAddMulOrderOfSqrt hK
    (TauCeti.Multiquadratic.exists_sq_eq_discr hK).choose_spec d hn

/-- For any imaginary quadratic number field $K$ ($\mathrm{disc}(K) < 0$), square root
$\delta \in K$ of $\mathrm{disc}(K)$, $d \ge 1$, and primitive binary quadratic form $Q_0$ of
discriminant $d^2 \mathrm{disc}(K)$, the proper automorphism group
$\mathrm{Aut}_{\mathrm{SL}_2(\mathbb{Z})}(Q_0)$ is explicitly isomorphic as a group to
$\mathcal{O}_d^\times$. -/
def stabilizerMulEquivUnitsIntAddMulOrderOfSqrt (hK : Module.finrank ℚ K = 2)
    (hneg : _root_.NumberField.discr K < 0) {δ : K} (hδ : δ ^ 2 = _root_.NumberField.discr K)
    (d : ℕ) [NeZero d] {Q₀ : BinaryQuadraticForm ℤ} (hprim : Q₀.IsPrimitive)
    (hdisc : Q₀.discrim = (d : ℤ) ^ 2 * _root_.NumberField.discr K) :
    MulAction.stabilizer SL(2, ℤ) Q₀ ≃* (intAddMulOrder K d).toSubalgebraˣ := by
  set Δ : ℤ := (d : ℤ) ^ 2 * _root_.NumberField.discr K
  have hΔ4 : Δ % 4 = 0 ∨ Δ % 4 = 1 := hdisc ▸ Q₀.discrim_emod_four_eq_zero_or_one
  have hΔ_neg : Δ < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos d))) hneg
  have : Fact (¬ IsSquare Δ) := ⟨fun hsq ↦ not_le_of_gt hΔ_neg (IsSquare.nonneg hsq)⟩
  exact (stabilizerEquivNormOneUnits hprim hdisc).trans <|
    (Subgroup.topEquiv.symm.trans
      (MulEquiv.subgroupCongr
        (QuadraticOrder.normOneUnits_eq_top_of_neg Δ hΔ4 hΔ_neg)).symm).symm.trans
      (Units.mapEquiv (toSubalgebraEquivIntAddMulOrderOfSqrt hK hδ d rfl hΔ4).toMulEquiv)

/-- Intrinsic proper automorphism isomorphism: $\mathrm{Aut}_{\mathrm{SL}_2(\mathbb{Z})}(Q_0)
\simeq \mathcal{O}_d^\times$ for any primitive form $Q_0$ of discriminant $d^2 \mathrm{disc}(K) <
0$. -/
def stabilizerMulEquivUnitsIntAddMulOrder (hK : Module.finrank ℚ K = 2)
    (hneg : _root_.NumberField.discr K < 0) (d : ℕ) [NeZero d]
    {Q₀ : BinaryQuadraticForm ℤ} (hprim : Q₀.IsPrimitive)
    (hdisc : Q₀.discrim = (d : ℤ) ^ 2 * _root_.NumberField.discr K) :
    MulAction.stabilizer SL(2, ℤ) Q₀ ≃* (intAddMulOrder K d).toSubalgebraˣ :=
  stabilizerMulEquivUnitsIntAddMulOrderOfSqrt hK hneg
    (TauCeti.Multiquadratic.exists_sq_eq_discr hK).choose_spec d hprim hdisc

/-- Every primitive integral binary quadratic form $Q_0$ of discriminant $d^2 \mathrm{disc}(K) < 0$
has proper automorphism group of cardinality $|\mathcal{O}_d^\times|$. -/
theorem card_stabilizer_eq_card_units_intAddMulOrder (hK : Module.finrank ℚ K = 2)
    (hneg : _root_.NumberField.discr K < 0) (d : ℕ) [NeZero d]
    {Q₀ : BinaryQuadraticForm ℤ} (hprim : Q₀.IsPrimitive)
    (hdisc : Q₀.discrim = (d : ℤ) ^ 2 * _root_.NumberField.discr K) :
    Nat.card (MulAction.stabilizer SL(2, ℤ) Q₀) =
      Nat.card (intAddMulOrder K d).toSubalgebraˣ :=
  Nat.card_congr (stabilizerMulEquivUnitsIntAddMulOrder hK hneg d hprim hdisc).toEquiv

/-- In an imaginary quadratic field $K$ ($\mathrm{disc}(K) < 0$), $|\mathcal{O}_d^\times|$ equals
$6$ if $d^2 \mathrm{disc}(K) = -3$, $4$ if $d^2 \mathrm{disc}(K) = -4$, and $2$ otherwise. -/
theorem card_units_intAddMulOrder_of_discr_neg (hK : Module.finrank ℚ K = 2)
    (hneg : _root_.NumberField.discr K < 0) (d : ℕ) [NeZero d] :
    let Δ := (d : ℤ) ^ 2 * _root_.NumberField.discr K
    Nat.card (intAddMulOrder K d).toSubalgebraˣ =
      if Δ = -3 then 6 else if Δ = -4 then 4 else 2 := by
  set Δ : ℤ := (d : ℤ) ^ 2 * _root_.NumberField.discr K
  have hΔ4 : Δ % 4 = 0 ∨ Δ % 4 = 1 :=
    (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK).isQuadraticDiscr.sq_mul (d : ℤ)
  have hΔ_neg : Δ < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos d))) hneg
  have : Fact (¬ IsSquare Δ) := ⟨fun hsq ↦ not_le_of_gt hΔ_neg (IsSquare.nonneg hsq)⟩
  obtain ⟨δ, hδ⟩ := TauCeti.Multiquadratic.exists_sq_eq_discr hK
  rw [← Nat.card_congr
    (Units.mapEquiv (toSubalgebraEquivIntAddMulOrderOfSqrt hK hδ d rfl hΔ4).toMulEquiv).toEquiv]
  exact QuadraticOrder.card_units_of_neg Δ hΔ4 hΔ_neg

/-- Hurwitz class number formula over the divisor lattice of overorders: for any imaginary
quadratic number field $K$ of fundamental discriminant $D_0 < 0$, any positive integer $f \ge 1$,
and $N = f^2 |D_0|$ (equivalently $-(N : \mathbb{Z}) = f^2 \mathrm{disc}(K)$), the Hurwitz class
number $H(N)$ equals the weighted sum of Picard cardinalities over the overorders of
$\mathcal{O}_f$:
\[
  H(N) = \sum_{d \mid f} \frac{2\,|\mathrm{Pic}(\mathcal{O}_d)|}{|\mathcal{O}_d^\times|}.
\] -/
theorem hurwitzClassNumber_eq_sum_divisors_pic_div_units (hK : Module.finrank ℚ K = 2)
    (hneg : _root_.NumberField.discr K < 0) {f : ℕ} [NeZero f] {N : ℕ}
    (hN : (f : ℤ) ^ 2 * _root_.NumberField.discr K = -(N : ℤ)) :
    hurwitzClassNumber N =
      ∑ d ∈ f.divisors.attach,
        (2 * (Nat.card (Pic (intAddMulOrder K d.1)) : ℚ)) /
          (Nat.card (intAddMulOrder K d.1).toSubalgebraˣ : ℚ) := by
  have hfund : (_root_.NumberField.discr K).IsFundamentalDiscr :=
    TauCeti.Multiquadratic.isFundamentalDiscr_discr hK
  have hf0 : f ≠ 0 := NeZero.ne f
  have hN_pos : 0 < N := by
    have hnegN : -(N : ℤ) < 0 :=
      hN ▸ mul_neg_of_pos_of_neg (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos f))) hneg
    omega
  have hN0 : N ≠ 0 := hN_pos.ne'
  rw [hurwitzClassNumber_eq_sum_card_primitiveReducedForms hN0]
  let term (g : ℕ) : ℚ := 2 * ((primitiveReducedForms (N / g ^ 2)).card : ℚ) /
    (if N / g ^ 2 = 3 then 6 else if N / g ^ 2 = 4 then 4 else 2 : ℚ)
  change ∑ g ∈ N.divisors with g ^ 2 ∣ N, term g = _
  have hsub : f.divisors ⊆ {g ∈ N.divisors | g ^ 2 ∣ N} := fun g hg ↦ by
    obtain ⟨d, hgd⟩ := Nat.dvd_of_mem_divisors hg
    have hg2N : g ^ 2 ∣ N := by
      rw [← Int.natCast_dvd_natCast, ← dvd_neg, ← hN, hgd]; push_cast
      exact ⟨(d : ℤ) ^ 2 * _root_.NumberField.discr K, by ring⟩
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨(dvd_pow_self g two_ne_zero).trans hg2N, hN0⟩, hg2N⟩
  have hvanish : ∀ g ∈ {g ∈ N.divisors | g ^ 2 ∣ N}, g ∉ f.divisors → term g = 0 := by
    intro g hg hg_not
    obtain ⟨hg_div, hg2⟩ := Finset.mem_filter.mp hg
    have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg_div
    have hnotdvd : ¬ (g ∣ f) := fun hdvd ↦ hg_not (Nat.mem_divisors.mpr ⟨hdvd, hf0⟩)
    set M := N / g ^ 2
    have hM_mul : g ^ 2 * M = N := Nat.mul_div_cancel' hg2
    have hM_pos : 0 < M := by
      by_contra hM0; rw [Nat.eq_zero_of_not_pos hM0, mul_zero] at hM_mul; exact hN0 hM_mul.symm
    have hempty : primitiveReducedForms M = ∅ := by
      by_contra hne
      obtain ⟨Q, hQ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hQ_disc : Q.discrim = -(M : ℤ) := ((mem_primitiveReducedForms hM_pos.ne').mp hQ).1
      have hM_quad : (-(M : ℤ)).IsQuadraticDiscr :=
        Int.isQuadraticDiscr_iff.mpr (hQ_disc ▸ Q.discrim_emod_four_eq_zero_or_one)
      have hM_ne : -(M : ℤ) ≠ 0 := by omega
      set d₁ := (-(M : ℤ)).conductorPart; set D₁ := (-(M : ℤ)).fundamentalDiscrPart
      have hdecomp : -(N : ℤ) = ((g * d₁ : ℕ) : ℤ) ^ 2 * D₁ := by
        have hMZ : -(N : ℤ) = (g : ℤ) ^ 2 * (-(M : ℤ)) := by
          have := congrArg (Nat.cast : ℕ → ℤ) hM_mul; push_cast at this; linarith
        rw [hMZ, Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hM_quad hM_ne]; push_cast; ring
      have hunique1 := Int.eq_fundamentalDiscrPart_and_conductorPart_of_eq
        hfund (Nat.pos_of_ne_zero hf0) hN.symm
      have hunique2 := Int.eq_fundamentalDiscrPart_and_conductorPart_of_eq
        (Int.isFundamentalDiscr_fundamentalDiscrPart hM_ne)
        (Nat.mul_pos hg_pos (Int.conductorPart_pos hM_quad hM_ne)) hdecomp
      exact hnotdvd ⟨d₁, (hunique2.2.trans hunique1.2.symm).symm⟩
    dsimp only [term]; rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div]
  rw [← Finset.sum_subset hsub hvanish, ← Finset.sum_attach f.divisors]
  refine Finset.sum_nbij'
    (fun g ↦ ⟨f / g.1,
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors g.2), hf0⟩⟩)
    (fun d ↦ ⟨f / d.1,
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2), hf0⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun g _ ↦ Subtype.ext (Nat.div_div_self (Nat.dvd_of_mem_divisors g.2) hf0))
    (fun d _ ↦ Subtype.ext (Nat.div_div_self (Nat.dvd_of_mem_divisors d.2) hf0)) fun g _ ↦ ?_
  let d : {d // d ∈ f.divisors} :=
    ⟨f / g.1, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors g.2), hf0⟩⟩
  have : NeZero d.1 := ⟨(Nat.pos_of_mem_divisors d.2).ne'⟩
  have hgd : g.1 * d.1 = f := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors g.2)
  have hNd : (d.1 : ℤ) ^ 2 * _root_.NumberField.discr K = -((N / g.1 ^ 2 : ℕ) : ℤ) := by
    have hM_mul := congrArg (Nat.cast : ℕ → ℤ)
      (Nat.mul_div_cancel' (Finset.mem_filter.mp (hsub g.2)).2)
    rw [Int.natCast_mul, Int.natCast_pow] at hM_mul
    have hfZ : (g.1 : ℤ) * (d.1 : ℤ) = (f : ℤ) := by exact_mod_cast hgd
    have hN_gd : (g.1 : ℤ) ^ 2 * ((d.1 : ℤ) ^ 2 * _root_.NumberField.discr K) = -(N : ℤ) := by
      calc (g.1 : ℤ) ^ 2 * ((d.1 : ℤ) ^ 2 * _root_.NumberField.discr K)
          = ((g.1 : ℤ) * (d.1 : ℤ)) ^ 2 * _root_.NumberField.discr K := by ring
        _ = -(N : ℤ) := by rw [hfZ, hN]
    exact mul_left_cancel₀
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors g.2).ne'))
      (by linear_combination hN_gd + hM_mul)
  dsimp only [term]
  rw [← card_pic_intAddMulOrder_eq_card_primitiveReducedForms hK hNd,
    card_units_intAddMulOrder_of_discr_neg hK hneg d.1, hNd]
  have h3 : (-((N / g.1 ^ 2 : ℕ) : ℤ) = -3) ↔ (N / g.1 ^ 2 = 3) := by omega
  have h4 : (-((N / g.1 ^ 2 : ℕ) : ℤ) = -4) ↔ (N / g.1 ^ 2 = 4) := by omega
  simp only [h3, h4]; split_ifs <;> norm_cast

/-- Explicit `N = f ^ 2 * |disc K|` specialization of
`hurwitzClassNumber_eq_sum_divisors_pic_div_units`. -/
theorem hurwitzClassNumber_mul_natAbs_discr (hK : Module.finrank ℚ K = 2)
    (hneg : _root_.NumberField.discr K < 0) (f : ℕ) [NeZero f] :
    hurwitzClassNumber (f ^ 2 * (_root_.NumberField.discr K).natAbs) =
      ∑ d ∈ f.divisors.attach,
        (2 * (Nat.card (Pic (intAddMulOrder K d.1)) : ℚ)) /
          (Nat.card (intAddMulOrder K d.1).toSubalgebraˣ : ℚ) := by
  refine hurwitzClassNumber_eq_sum_divisors_pic_div_units hK hneg ?_
  rw [Nat.cast_mul, Nat.cast_pow, Int.ofNat_natAbs_of_nonpos hneg.le]; ring

end ImaginaryQuadraticOrders

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete non-vacuity witness for ideal class monoid stratification: for the order
$\mathcal{O}_2 = \mathbb{Z}[2i]$ of conductor $2$ in $K = \mathbb{Q}(i)$ ($D_0 = -4$),
$|\mathrm{Pic}(\mathcal{O}_1)| = 1$, $|\mathrm{Pic}(\mathcal{O}_2)| = 1$, and
$|\mathrm{ICM}(\mathcal{O}_2)| = 2$. -/
theorem card_idealClassMonoid_intAddMulOrder_two_gaussian :
    let _ : Fact (¬ IsSquare (-4 : ℤ)) := Int.instFactNotIsSquareNegNatCast 4
    let K := QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0
    Nat.card (Pic (intAddMulOrder K 1)) = 1 ∧
      Nat.card (Pic (intAddMulOrder K 2)) = 1 ∧
      Nat.card (IdealClassMonoid (intAddMulOrder K 2)) = 2 := by
  let _ : Fact (¬ IsSquare (-4 : ℤ)) := Int.instFactNotIsSquareNegNatCast 4
  set K := QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hfund : (-4 : ℤ).IsFundamentalDiscr := by
    rw [show (-4 : ℤ) = 4 * (-1) from rfl, Int.isFundamentalDiscr_four_mul]
    exact ⟨squarefree_one.neg, Or.inr rfl⟩
  have hdiscr : _root_.NumberField.discr K = -4 :=
    (QuadraticOrder.discr_quadraticAlgebra_eq_fundamentalDiscrPart (-4) (Or.inl rfl)).trans
      hfund.fundamentalDiscrPart_eq
  have hpic1 : Nat.card (Pic (intAddMulOrder K 1)) = 1 := by
    rw [card_pic_intAddMulOrder_eq_card_primitiveReducedForms hK (n := 4) (by rw [hdiscr]; ring)]
    decide +kernel
  have hpic2 : Nat.card (Pic (intAddMulOrder K 2)) = 1 := by
    rw [card_pic_intAddMulOrder_eq_card_primitiveReducedForms hK (n := 16) (by rw [hdiscr]; ring)]
    decide +kernel
  refine ⟨hpic1, hpic2, ?_⟩
  rw [NumberFieldOrder.card_idealClassMonoid_intAddMulOrder_eq_sum_divisors hK 2,
    show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp only [one_ne_zero, ↓reduceDIte, OfNat.ofNat_ne_zero, hpic1, hpic2]

/-- Concrete non-vacuity witness for the Hurwitz class number overorder formula: for
$K = \mathbb{Q}(\sqrt{-3})$ ($D_0 = -3$) and conductor $f = 2$ ($N = 12$), summing
$2 |\mathrm{Pic}(\mathcal{O}_d)| / |\mathcal{O}_d^\times|$ over $d \in \{1, 2\}$ yields
$4 / 3 = H(12)$. -/
theorem hurwitzClassNumber_twelve_overorder_witness :
    let _ : Fact (¬ IsSquare (-3 : ℤ)) := Int.instFactNotIsSquareNegNatCast 3
    let K := QuadraticAlgebra ℚ ((-3 : ℤ) : ℚ) 0
    (∑ d ∈ (2 : ℕ).divisors.attach,
      (2 * (Nat.card (Pic (intAddMulOrder K d.1)) : ℚ)) /
        (Nat.card (intAddMulOrder K d.1).toSubalgebraˣ : ℚ)) = 4 / 3 ∧
      hurwitzClassNumber 12 = 4 / 3 := by
  let _ : Fact (¬ IsSquare (-3 : ℤ)) := Int.instFactNotIsSquareNegNatCast 3
  set K := QuadraticAlgebra ℚ ((-3 : ℤ) : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hfund : (-3 : ℤ).IsFundamentalDiscr :=
    Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨rfl, Int.prime_three.squarefree.neg⟩)
  have hdiscr : _root_.NumberField.discr K = -3 :=
    (QuadraticOrder.discr_quadraticAlgebra_eq_fundamentalDiscrPart (-3) (Or.inr rfl)).trans
      hfund.fundamentalDiscrPart_eq
  have hneg : _root_.NumberField.discr K < 0 := by rw [hdiscr]; decide
  have hsum := (hurwitzClassNumber_eq_sum_divisors_pic_div_units hK hneg (f := 2) (N := 12)
    (by rw [hdiscr]; norm_num)).symm
  exact ⟨hsum.trans hurwitzClassNumber_twelve, hurwitzClassNumber_twelve⟩

end ConcreteWitnesses

end TauCeti.BinaryQuadraticForm
