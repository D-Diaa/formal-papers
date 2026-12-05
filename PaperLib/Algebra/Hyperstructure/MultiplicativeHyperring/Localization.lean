module

public import PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.PrimeTheory
public import Mathlib.RingTheory.Localization.Defs

/-!
# Localization of Multiplicative Hyperrings at Scalar Submonoids

This module develops localization and hyperideal contraction/extension for commutative
multiplicative hyperrings at scalar-acting multiplicatively closed subsets on top of
`PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.PrimeTheory`:

1. **Scalar submonoids (`ScalarSubmonoid`)**: subsets `S` containing `1`, closed under `hmul`, and
   acting singleton-wise on `R` (`∀ s ∈ S, ∀ x : R, ∃ y : R, s ∘ x = {y}`). Under
   `IsHyperringIdentity` and `HyperringZeroAbsorb`, `S` forms a `CommMonoid` and induces a
   commuting family of additive group endomorphisms `S.smulElem s`.
2. **Hyperring of fractions (`ScalarLocalization R S`)**: the quotient `(R × S) / ~` equipped with
   `AddCommGroup`, `CommMultiplicativeHyperring`, `HyperringZeroAbsorb`, `IsHyperringIdentity`
   (and `IsScalarHyperringIdentity` when `R` has it), the canonical good homomorphism
   `ScalarLocalization.mkHom`, and the inverse law `mkHom s ∘ mk 1 s = {1}`.
3. **Hyperideal extension and contraction**: `Hyperideal.extend`,
   `Hyperideal.extend_comap_mkHom`, `Hyperideal.comap_mkHom_extend_of_colon`, and
   `Hyperideal.exists_comap_mkHom_eq_iff` proving
   `I = J.comap mkHom ↔ ∀ s ∈ S, ∀ x, s ∘ x ⊆ I → x ∈ I`.
4. **Ordinary-ring bridge (`DiscreteMulHyper`)**: `DiscreteMulHyper.scalarSubmonoid` lifting any
   `S : Submonoid A` to `ScalarSubmonoid (DiscreteMulHyper A)` and the canonical hyperring
   isomorphism `DiscreteMulHyper.localizationEquiv`.

## Main definitions

- `PaperLib.Hyperring.ScalarSubmonoid`, `PaperLib.Hyperring.ScalarSubmonoid.smulElem`,
  `PaperLib.Hyperring.ScalarSubmonoid.instCommMonoid`: scalar-acting denominator submonoids and
  their scalar action.
- `PaperLib.Hyperring.ScalarLocalization`, `PaperLib.Hyperring.ScalarLocalization.mk`,
  `PaperLib.Hyperring.ScalarLocalization.mkHom`,
  `PaperLib.Hyperring.ScalarLocalization.instCommMultiplicativeHyperring`,
  `PaperLib.Hyperring.ScalarLocalization.instIsHyperringIdentity`: localization hyperring `S⁻¹ R`.
- `PaperLib.Hyperring.Hyperideal.extend`: hyperideal extension to `ScalarLocalization R S`.
- `PaperLib.Hyperring.DiscreteMulHyper.scalarSubmonoid`,
  `PaperLib.Hyperring.DiscreteMulHyper.localizationEquiv`: identification of scalar hyperring
  localization with ordinary ring localization on `DiscreteMulHyper A`.

## Main results

- `PaperLib.Hyperring.ScalarLocalization.hmul_mkHom_inv`,
  `PaperLib.Hyperring.ScalarLocalization.mk_smulElem_one_hmul_inv`: inversion of denominators in
  `ScalarLocalization R S`.
- `PaperLib.Hyperring.Hyperideal.extend_comap_mkHom`,
  `PaperLib.Hyperring.Hyperideal.comap_mkHom_extend_of_colon`,
  `PaperLib.Hyperring.Hyperideal.exists_comap_mkHom_eq_iff`: extension/contraction duality for
  localized hyperideals.
- `PaperLib.Hyperring.DiscreteMulHyper.localizationEquiv_mk`,
  `PaperLib.Hyperring.DiscreteMulHyper.localizationEquiv_mkHom`: compatibility of the discrete
  localization isomorphism with fractions and canonical maps.

## References

- R. Ameri, A. Kordi, and Š. Hošková-Mayerová, *Multiplicative hyperring of fractions and coprime
  hyperideals*, An. Ştiinţ. Univ. "Ovidius" Constanţa Ser. Mat. **25** (2017), no. 1, 5–23,
  `doi:10.1515/auom-2017-0001`.
- U. Dasgupta, *On prime and primary hyperideals of a multiplicative hyperring*,
  An. Ştiinţ. Univ. Al. I. Cuza Iaşi. Mat. (N.S.) **58** (2012), no. 1, 19–37,
  `doi:10.2478/v10157-011-0039-7`.
- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
-/

public section

namespace PaperLib.Hyperring

open scoped Pointwise

/-! ### Section 1: Scalar-Acting Multiplicatively Closed Subsets -/

/-- A scalar-acting submonoid of a multiplicative hyperring with `1`: a subset `S` containing `1`,
closed under `hmul`, and acting singleton-wise (`s ∘ x = {y}`) on all of `R`. -/
@[ext] structure ScalarSubmonoid (R : Type*) [HyperMul R] [One R] where
  /-- Underlying carrier set of scalar denominators. -/
  carrier : Set R
  /-- `1 ∈ S`. -/
  one_mem' : (1 : R) ∈ carrier
  /-- Every `s ∈ S` acts singleton-wise on `R`. -/
  hmul_singleton' : ∀ {s : R}, s ∈ carrier → ∀ x : R, ∃ y : R, HyperMul.hmul s x = {y}
  /-- Closure under binary hypermultiplication `s, t ∈ S → s ∘ t ⊆ S`. -/
  hmul_mem' : ∀ {s t : R}, s ∈ carrier → t ∈ carrier → HyperMul.hmul s t ⊆ carrier

namespace ScalarSubmonoid

section Basic
variable {R : Type*} [HyperMul R] [One R]

/-- `SetLike` instance for `ScalarSubmonoid R`. -/
instance instSetLike : SetLike (ScalarSubmonoid R) R where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by
    cases S₁; cases S₂; congr

lemma one_mem (S : ScalarSubmonoid R) : (1 : R) ∈ S := S.one_mem'

lemma hmul_singleton (S : ScalarSubmonoid R) {s : R} (hs : s ∈ S) (x : R) :
    ∃ y : R, HyperMul.hmul s x = {y} := S.hmul_singleton' hs x

lemma hmul_subset (S : ScalarSubmonoid R) {s t : R} (hs : s ∈ S) (ht : t ∈ S) :
    HyperMul.hmul s t ⊆ (S : Set R) := S.hmul_mem' hs ht

/-- Unique scalar product element `s · x` for `s : S` and `x : R`. -/
noncomputable def smulElem (S : ScalarSubmonoid R) (s : S) (x : R) : R :=
  Classical.choose (S.hmul_singleton s.2 x)

/-- `s ∘ x = {S.smulElem s x}` for every `s : S` and `x : R`. -/
@[simp, grind =] lemma hmul_coe_eq_singleton (S : ScalarSubmonoid R) (s : S) (x : R) :
    HyperMul.hmul (s : R) x = {S.smulElem s x} :=
  Classical.choose_spec (S.hmul_singleton s.2 x)

/-- Equality `S.smulElem s x = y` iff `HyperMul.hmul s x = {y}`. -/
lemma smulElem_eq_iff (S : ScalarSubmonoid R) (s : S) (x y : R) :
    S.smulElem s x = y ↔ HyperMul.hmul (s : R) x = {y} := by
  rw [hmul_coe_eq_singleton, Set.singleton_eq_singleton_iff]

/-- Multiplication on `S` defined by the unique element of `s ∘ t`. -/
noncomputable instance instMul (S : ScalarSubmonoid R) : Mul S where
  mul s t :=
    ⟨S.smulElem s t.1, S.hmul_subset s.2 t.2 (by rw [hmul_coe_eq_singleton]; rfl)⟩

/-- Identity element `1 : S`. -/
instance instOne (S : ScalarSubmonoid R) : One S where
  one := ⟨1, S.one_mem⟩

lemma coe_one (S : ScalarSubmonoid R) : ((1 : S) : R) = 1 := rfl

@[simp, grind =] lemma coe_mul (S : ScalarSubmonoid R) (s t : S) :
    ((s * t : S) : R) = S.smulElem s t.1 := rfl

end Basic

section CommHyper
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R] [One R]

/-- Right scalar product `x ∘ s = {S.smulElem s x}`. -/
@[simp, grind =] lemma coe_hmul_eq_singleton (S : ScalarSubmonoid R) (x : R) (s : S) :
    HyperMul.hmul x (s : R) = {S.smulElem s x} := by
  rw [CommMultiplicativeHyperring.hmul_comm, hmul_coe_eq_singleton]

/-- Left elementwise lifting `(s : R) ∘ B` equals `S.smulElem s '' B`. -/
lemma hmulLeft_coe_eq_image (S : ScalarSubmonoid R) (s : S) (B : Set R) :
    hmulLeft (s : R) B = S.smulElem s '' B := by
  ext z
  simp only [mem_hmulLeft_iff, hmul_coe_eq_singleton, Set.mem_singleton_iff, Set.mem_image]
  exact ⟨fun ⟨b, hb, hzb⟩ ↦ ⟨b, hb, hzb.symm⟩, fun ⟨b, hb, hzb⟩ ↦ ⟨b, hb, hzb.symm⟩⟩

/-- `S.smulElem s 0 = 0` under zero absorption. -/
@[simp, grind =] lemma smulElem_zero [HyperringZeroAbsorb R] (S : ScalarSubmonoid R) (s : S) :
    S.smulElem s 0 = 0 := by
  rw [smulElem_eq_iff, HyperringZeroAbsorb.hmul_zero]

/-- `S.smulElem s` distributes over addition. -/
@[simp, grind =] lemma smulElem_add (S : ScalarSubmonoid R) (s : S) (x y : R) :
    S.smulElem s (x + y) = S.smulElem s x + S.smulElem s y := by
  have hz : S.smulElem s (x + y) ∈ HyperMul.hmul (s : R) (x + y) := by
    rw [hmul_coe_eq_singleton]; rfl
  rcases MultiplicativeHyperring.hmul_add_subset (s : R) x y hz with
    ⟨u, hu, v, hv, huv⟩
  rw [hmul_coe_eq_singleton, Set.mem_singleton_iff] at hu hv
  rw [← huv, hu, hv]

/-- `S.smulElem s` commutes with negation. -/
@[simp, grind =] lemma smulElem_neg (S : ScalarSubmonoid R) (s : S) (x : R) :
    S.smulElem s (-x) = -S.smulElem s x := by
  have hz : S.smulElem s (-x) ∈ HyperMul.hmul (s : R) (-x) := by
    rw [hmul_coe_eq_singleton]; rfl
  rw [MultiplicativeHyperring.hmul_neg, hmul_coe_eq_singleton, Set.image_singleton,
    Set.mem_singleton_iff] at hz
  exact hz

/-- `S.smulElem` commutes with binary hypermultiplication: `s · (a ∘ b) = (s · a) ∘ b`. -/
lemma image_smulElem_hmul (S : ScalarSubmonoid R) (s : S) (a b : R) :
    S.smulElem s '' HyperMul.hmul a b = HyperMul.hmul (S.smulElem s a) b := by
  have hL : hmulLeft (s : R) (HyperMul.hmul a b) = S.smulElem s '' HyperMul.hmul a b :=
    hmulLeft_coe_eq_image S s (HyperMul.hmul a b)
  have hR : hmulRight (HyperMul.hmul (s : R) a) b = HyperMul.hmul (S.smulElem s a) b := by
    rw [hmul_coe_eq_singleton, hmulRight_singleton]
  rw [← hL, ← hR, hmulLeft_def, hmulRight_def, MultiplicativeHyperring.hmul_assoc]

/-- `S.smulElem` commutes with binary hypermultiplication on the right. -/
lemma image_smulElem_hmul_right (S : ScalarSubmonoid R) (s : S) (a b : R) :
    S.smulElem s '' HyperMul.hmul a b = HyperMul.hmul a (S.smulElem s b) := by
  rw [CommMultiplicativeHyperring.hmul_comm a b, image_smulElem_hmul,
    CommMultiplicativeHyperring.hmul_comm]

/-- `S.smulElem (s * t) x = S.smulElem s (S.smulElem t x)`. -/
lemma smulElem_mul (S : ScalarSubmonoid R) (s t : S) (x : R) :
    S.smulElem (s * t) x = S.smulElem s (S.smulElem t x) := by
  have h1 : HyperMul.hmul ((s * t : S) : R) x =
      hmulRight (HyperMul.hmul (s : R) t.1) x := by
    rw [coe_mul, hmul_coe_eq_singleton, hmulRight_singleton]
  have h2 : hmulLeft (s : R) (HyperMul.hmul (t : R) x) =
      {S.smulElem s (S.smulElem t x)} := by
    rw [hmul_coe_eq_singleton, hmulLeft_singleton, hmul_coe_eq_singleton]
  rw [hmulRight_def, MultiplicativeHyperring.hmul_assoc, ← hmulLeft_def, h2,
    hmul_coe_eq_singleton, Set.singleton_eq_singleton_iff] at h1
  exact h1

/-- Commutativity of scalar action:
`S.smulElem s (S.smulElem t x) = S.smulElem t (S.smulElem s x)`. -/
lemma smulElem_comm (S : ScalarSubmonoid R) (s t : S) (x : R) :
    S.smulElem s (S.smulElem t x) = S.smulElem t (S.smulElem s x) := by
  have hst : s * t = t * s := by
    apply Subtype.ext
    rw [coe_mul, coe_mul, smulElem_eq_iff, CommMultiplicativeHyperring.hmul_comm,
      hmul_coe_eq_singleton]
  rw [← smulElem_mul, hst, smulElem_mul]

section Unital
variable [IsHyperringIdentity R]

/-- `S.smulElem 1 x = x` under `IsHyperringIdentity R`. -/
@[simp, grind =] lemma smulElem_one (S : ScalarSubmonoid R) (x : R) :
    S.smulElem (1 : S) x = x := by
  have hmem : x ∈ HyperMul.hmul ((1 : S) : R) x := by
    rw [coe_one]; exact IsHyperringIdentity.one_mem_hmul x
  rw [hmul_coe_eq_singleton, Set.mem_singleton_iff] at hmem
  exact hmem.symm

/-- `CommMonoid` structure on `S : ScalarSubmonoid R`. -/
noncomputable instance instCommMonoid (S : ScalarSubmonoid R) : CommMonoid S where
  mul_assoc s t u := by
    apply Subtype.ext
    change S.smulElem (s * t) u.1 = S.smulElem s (S.smulElem t u.1)
    exact smulElem_mul S s t u.1
  one_mul s := by
    apply Subtype.ext
    exact smulElem_one S s.1
  mul_one s := by
    apply Subtype.ext
    rw [coe_mul, smulElem_eq_iff, coe_one, CommMultiplicativeHyperring.hmul_comm,
      ← coe_one S, hmul_coe_eq_singleton, smulElem_one]
  mul_comm s t := by
    apply Subtype.ext
    rw [coe_mul, coe_mul, smulElem_eq_iff, CommMultiplicativeHyperring.hmul_comm,
      hmul_coe_eq_singleton]

end Unital
end CommHyper
end ScalarSubmonoid

/-! ### Section 2: Localization Hyperring `ScalarLocalization R S` -/

section LocalizationDefs
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R] [One R] [IsHyperringIdentity
    R]
  (S : ScalarSubmonoid R)

/-- Equivalence relation `(a₁, s₁) ~ (a₂, s₂)` on `R × S`: there exists `u : S` such that
`u · (s₂ · a₁) = u · (s₁ · a₂)`. -/
@[expose] def scalarLocRel (p q : R × S) : Prop :=
  ∃ u : S, S.smulElem u (S.smulElem q.2 p.1) = S.smulElem u (S.smulElem p.2 q.1)

/-- Equivalence `Setoid` on `R × S` defining `ScalarLocalization R S`. -/
@[expose] def scalarLocSetoid : Setoid (R × S) where
  r := scalarLocRel S
  iseqv :=
    { refl := fun p ↦ ⟨1, rfl⟩
      symm := fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩
      trans := fun {p q r} ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
        refine ⟨u * v * q.2, ?_⟩
        calc S.smulElem (u * v * q.2) (S.smulElem r.2 p.1)
            = S.smulElem v (S.smulElem r.2 (S.smulElem u (S.smulElem q.2 p.1))) := by
              rw [ScalarSubmonoid.smulElem_mul, ScalarSubmonoid.smulElem_mul,
                S.smulElem_comm q.2 r.2, S.smulElem_comm v r.2, S.smulElem_comm u r.2,
                S.smulElem_comm u v, S.smulElem_comm r.2 v]
          _ = S.smulElem v (S.smulElem r.2 (S.smulElem u (S.smulElem p.2 q.1))) := by rw [hu]
          _ = S.smulElem u (S.smulElem p.2 (S.smulElem v (S.smulElem r.2 q.1))) := by
              rw [S.smulElem_comm u p.2, S.smulElem_comm r.2 p.2, S.smulElem_comm v p.2,
                S.smulElem_comm r.2 u, S.smulElem_comm v u, S.smulElem_comm p.2 u]
          _ = S.smulElem u (S.smulElem p.2 (S.smulElem v (S.smulElem q.2 r.1))) := by rw [hv]
          _ = S.smulElem (u * v * q.2) (S.smulElem p.2 r.1) := by
              rw [ScalarSubmonoid.smulElem_mul, ScalarSubmonoid.smulElem_mul,
                S.smulElem_comm p.2 v, S.smulElem_comm p.2 q.2] }

variable (R) in
/-- Localization `S⁻¹ R` of a commutative multiplicative hyperring `R` at a scalar submonoid `S`. -/
@[expose] def ScalarLocalization : Type _ := Quotient (scalarLocSetoid S)

end LocalizationDefs

namespace ScalarLocalization

section Core
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R] [One R] [IsHyperringIdentity
    R]
  {S : ScalarSubmonoid R}

/-- Fraction constructor `a / s` in `ScalarLocalization R S`. -/
@[expose] def mk (a : R) (s : S) : ScalarLocalization R S := Quotient.mk (scalarLocSetoid S) (a, s)

omit [IsHyperringIdentity R] in
/-- Surjectivity / induction principle for `ScalarLocalization R S`. -/
@[elab_as_elim]
lemma induction_on {motive : ScalarLocalization R S → Prop} (q : ScalarLocalization R S)
    (h : ∀ (a : R) (s : S), motive (mk a s)) : motive q :=
  Quotient.inductionOn q fun p ↦ h p.1 p.2

omit [IsHyperringIdentity R] in
/-- Existence of numerator/denominator representation for every element of
`ScalarLocalization R S`. -/
lemma exists_mk (q : ScalarLocalization R S) : ∃ (a : R) (s : S), mk a s = q := by
  induction q using induction_on with | h a s => exact ⟨a, s, rfl⟩

omit [IsHyperringIdentity R] in
/-- Equality of fractions `mk a₁ s₁ = mk a₂ s₂` iff `∃ u : S, u · (s₂ · a₁) = u · (s₁ · a₂)`. -/
@[grind =] lemma mk_eq_iff {a₁ a₂ : R} {s₁ s₂ : S} :
    mk a₁ s₁ = mk a₂ s₂ ↔
      ∃ u : S, S.smulElem u (S.smulElem s₂ a₁) = S.smulElem u (S.smulElem s₁ a₂) :=
  Quotient.eq (r := scalarLocSetoid S)

/-- Canceling a scalar factor `u : S` from numerator and denominator. -/
@[simp] lemma mk_smulElem_mul (u : S) (a : R) (s : S) :
    mk (S.smulElem u a) (u * s) = mk a s := by
  rw [mk_eq_iff]
  refine ⟨1, ?_⟩
  simp only [ScalarSubmonoid.smulElem_one, ScalarSubmonoid.smulElem_mul]
  rw [S.smulElem_comm s u a]

instance instZero : Zero (ScalarLocalization R S) := ⟨mk 0 1⟩

instance instOne : One (ScalarLocalization R S) := ⟨mk 1 1⟩

omit [IsHyperringIdentity R] in
lemma zero_def : (0 : ScalarLocalization R S) = mk 0 1 := rfl

omit [IsHyperringIdentity R] in
lemma one_def : (1 : ScalarLocalization R S) = mk 1 1 := rfl

omit [IsHyperringIdentity R] in
/-- Zero numerator gives zero in `ScalarLocalization R S`. -/
@[simp, grind =] lemma mk_zero [HyperringZeroAbsorb R] (s : S) :
    mk (0 : R) s = (0 : ScalarLocalization R S) := by
  rw [zero_def, mk_eq_iff]
  refine ⟨1, ?_⟩
  simp

/-- Self-fraction `mk s.1 s = 1`. -/
@[simp, grind =] lemma mk_self (s : S) : mk (s : R) s = (1 : ScalarLocalization R S) := by
  rw [one_def, mk_eq_iff]
  refine ⟨1, ?_⟩
  simp only [ScalarSubmonoid.smulElem_one]
  symm
  rw [S.smulElem_eq_iff, ← S.coe_one, S.coe_hmul_eq_singleton, S.smulElem_one]

/-- Addition on `ScalarLocalization R S`. -/
noncomputable instance instAdd : Add (ScalarLocalization R S) where
  add := Quotient.lift₂
    (fun p q ↦ mk (S.smulElem q.2 p.1 + S.smulElem p.2 q.1) (p.2 * q.2))
    fun ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
      rw [mk_eq_iff]
      refine ⟨u * v, ?_⟩
      dsimp only at hu hv ⊢
      simp only [ScalarSubmonoid.smulElem_add, ScalarSubmonoid.smulElem_mul]
      have h1 : S.smulElem u (S.smulElem v (S.smulElem t₁ (S.smulElem t₂ (S.smulElem s₂ a₁)))) =
          S.smulElem u (S.smulElem v (S.smulElem s₁ (S.smulElem s₂ (S.smulElem t₂ b₁)))) := by
        calc S.smulElem u (S.smulElem v (S.smulElem t₁ (S.smulElem t₂ (S.smulElem s₂ a₁))))
            = S.smulElem v (S.smulElem t₂ (S.smulElem s₂ (S.smulElem u (S.smulElem t₁ a₁)))) := by
              simp only [S.smulElem_comm]
          _ = S.smulElem v (S.smulElem t₂ (S.smulElem s₂ (S.smulElem u (S.smulElem s₁ b₁)))) := by
              rw [hu]
          _ = S.smulElem u (S.smulElem v (S.smulElem s₁ (S.smulElem s₂ (S.smulElem t₂ b₁)))) := by
              simp only [S.smulElem_comm]
      have h2 : S.smulElem u (S.smulElem v (S.smulElem t₁ (S.smulElem t₂ (S.smulElem s₁ a₂)))) =
          S.smulElem u (S.smulElem v (S.smulElem s₁ (S.smulElem s₂ (S.smulElem t₁ b₂)))) := by
        calc S.smulElem u (S.smulElem v (S.smulElem t₁ (S.smulElem t₂ (S.smulElem s₁ a₂))))
            = S.smulElem u (S.smulElem t₁ (S.smulElem s₁ (S.smulElem v (S.smulElem t₂ a₂)))) := by
              simp only [S.smulElem_comm]
          _ = S.smulElem u (S.smulElem t₁ (S.smulElem s₁ (S.smulElem v (S.smulElem s₂ b₂)))) := by
              rw [hv]
          _ = S.smulElem u (S.smulElem v (S.smulElem s₁ (S.smulElem s₂ (S.smulElem t₁ b₂)))) := by
              simp only [S.smulElem_comm]
      rw [h1, h2]

omit [IsHyperringIdentity R] in
@[simp, grind =] lemma mk_add (a₁ a₂ : R) (s₁ s₂ : S) :
    mk a₁ s₁ + mk a₂ s₂ = mk (S.smulElem s₂ a₁ + S.smulElem s₁ a₂) (s₁ * s₂) := rfl

lemma mk_add_same (a₁ a₂ : R) (s : S) :
    mk a₁ s + mk a₂ s = mk (a₁ + a₂) s := by
  rw [mk_add, ← ScalarSubmonoid.smulElem_add, mk_smulElem_mul]

/-- Negation on `ScalarLocalization R S`. -/
instance instNeg : Neg (ScalarLocalization R S) where
  neg := Quotient.lift (fun p ↦ mk (-p.1) p.2) fun ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ ⟨u, hu⟩ ↦ by
    rw [mk_eq_iff]
    refine ⟨u, ?_⟩
    dsimp only at hu ⊢
    simp only [ScalarSubmonoid.smulElem_neg, hu]

omit [IsHyperringIdentity R] in
@[simp, grind =] lemma mk_neg (a : R) (s : S) : -mk a s = mk (-a) s := rfl

/-- Additive abelian group structure on `ScalarLocalization R S`. -/
noncomputable instance instAddCommGroup [HyperringZeroAbsorb R] :
    AddCommGroup (ScalarLocalization R S) where
  add_assoc a b c := by
    induction a using induction_on with | h x s₁ =>
    induction b using induction_on with | h y s₂ =>
    induction c using induction_on with | h z s₃ =>
    rw [mk_add, mk_add, mk_add, mk_add, S.smulElem_add, S.smulElem_add,
      ← S.smulElem_mul, ← S.smulElem_mul, ← S.smulElem_mul, ← S.smulElem_mul,
      mul_assoc s₁ s₂ s₃, add_assoc]
    congr 2
    · rw [mul_comm s₃ s₂]
    · rw [mul_comm s₃ s₁]
  zero_add a := by
    induction a using induction_on with | h x s =>
    rw [zero_def, mk_add, S.smulElem_zero, zero_add, S.smulElem_one, one_mul]
  add_zero a := by
    induction a using induction_on with | h x s =>
    rw [zero_def, mk_add, S.smulElem_zero, add_zero, S.smulElem_one, mul_one]
  nsmul := nsmulRec
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by
    induction a using induction_on with | h x s =>
    rw [mk_neg, mk_add_same, neg_add_cancel, mk_zero]
  add_comm a b := by
    induction a using induction_on with | h x s₁ =>
    induction b using induction_on with | h y s₂ =>
    rw [mk_add, mk_add, add_comm (S.smulElem s₂ x), mul_comm s₁ s₂]

@[simp, grind =] lemma mk_sub [HyperringZeroAbsorb R] (a₁ a₂ : R) (s₁ s₂ : S) :
    mk a₁ s₁ - mk a₂ s₂ = mk (S.smulElem s₂ a₁ - S.smulElem s₁ a₂) (s₁ * s₂) := by
  rw [sub_eq_add_neg, mk_neg, mk_add, S.smulElem_neg, ← sub_eq_add_neg]

/-- Hypermultiplication on `ScalarLocalization R S`:
`(a₁ / s₁) ∘ (a₂ / s₂) = {z / (s₁ s₂) | z ∈ a₁ ∘ a₂}`. -/
noncomputable instance instHyperMul : HyperMul (ScalarLocalization R S) where
  hmul := Quotient.lift₂ (fun p q ↦ (fun w ↦ mk w (p.2 * q.2)) '' HyperMul.hmul p.1 q.1)
    fun ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
      have hsub : ∀ {x₁ x₂ y₁ y₂ : R} {p₁ p₂ q₁ q₂ : S},
          scalarLocRel S (x₁, p₁) (x₂, p₂) → scalarLocRel S (y₁, q₁) (y₂, q₂) →
          (fun w ↦ mk w (p₁ * q₁)) '' HyperMul.hmul x₁ y₁ ⊆
            (fun w ↦ mk w (p₂ * q₂)) '' HyperMul.hmul x₂ y₂ := by
        intro x₁ x₂ y₁ y₂ p₁ p₂ q₁ q₂ ⟨u', hu'⟩ ⟨v', hv'⟩ z ⟨w, hw, hzw⟩
        dsimp only at hu' hv'
        have hw_img1 : S.smulElem u' (S.smulElem p₂ (S.smulElem v' (S.smulElem q₂ w))) ∈
            HyperMul.hmul (S.smulElem u' (S.smulElem p₂ x₁))
              (S.smulElem v' (S.smulElem q₂ y₁)) := by
          have hq : S.smulElem q₂ w ∈ HyperMul.hmul x₁ (S.smulElem q₂ y₁) :=
            (S.image_smulElem_hmul_right q₂ x₁ y₁) ▸ ⟨w, hw, rfl⟩
          have hvq : S.smulElem v' (S.smulElem q₂ w) ∈
              HyperMul.hmul x₁ (S.smulElem v' (S.smulElem q₂ y₁)) :=
            (S.image_smulElem_hmul_right v' x₁ (S.smulElem q₂ y₁)) ▸ ⟨_, hq, rfl⟩
          have hpvq : S.smulElem p₂ (S.smulElem v' (S.smulElem q₂ w)) ∈
              HyperMul.hmul (S.smulElem p₂ x₁) (S.smulElem v' (S.smulElem q₂ y₁)) :=
            (S.image_smulElem_hmul p₂ x₁ (S.smulElem v' (S.smulElem q₂ y₁))) ▸ ⟨_, hvq, rfl⟩
          exact (S.image_smulElem_hmul u' (S.smulElem p₂ x₁)
            (S.smulElem v' (S.smulElem q₂ y₁))) ▸ ⟨_, hpvq, rfl⟩
        rw [hu', hv'] at hw_img1
        have hw_img2 : HyperMul.hmul (S.smulElem u' (S.smulElem p₁ x₂))
            (S.smulElem v' (S.smulElem q₁ y₂)) =
            (fun a ↦ S.smulElem u' (S.smulElem p₁ (S.smulElem v' (S.smulElem q₁ a)))) ''
              HyperMul.hmul x₂ y₂ := by
          ext t
          have h1 := S.image_smulElem_hmul u' (S.smulElem p₁ x₂) (S.smulElem v' (S.smulElem q₁ y₂))
          have h2 := S.image_smulElem_hmul p₁ x₂ (S.smulElem v' (S.smulElem q₁ y₂))
          have h3 := S.image_smulElem_hmul_right v' x₂ (S.smulElem q₁ y₂)
          have h4 := S.image_smulElem_hmul_right q₁ x₂ y₂
          rw [← h1, ← h2, ← h3, ← h4]
          simp only [Set.mem_image]
          constructor
          · rintro ⟨a, ⟨b, ⟨c, ⟨d, hd, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨d, hd, rfl⟩
          · rintro ⟨d, hd, rfl⟩
            exact ⟨_, ⟨_, ⟨_, ⟨d, hd, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        rw [hw_img2] at hw_img1
        rcases hw_img1 with ⟨w', hw', hww'⟩
        refine ⟨w', hw', ?_⟩
        rw [← hzw, mk_eq_iff]
        refine ⟨u' * v', ?_⟩
        dsimp only at hww' ⊢
        simp only [ScalarSubmonoid.smulElem_mul]
        calc S.smulElem u' (S.smulElem v' (S.smulElem p₁ (S.smulElem q₁ w')))
            = S.smulElem u' (S.smulElem p₁ (S.smulElem v' (S.smulElem q₁ w'))) := by
              rw [S.smulElem_comm v' p₁]
          _ = S.smulElem u' (S.smulElem p₂ (S.smulElem v' (S.smulElem q₂ w))) := hww'
          _ = S.smulElem u' (S.smulElem v' (S.smulElem p₂ (S.smulElem q₂ w))) := by
              rw [S.smulElem_comm p₂ v']
      exact Set.Subset.antisymm (hsub ⟨u, hu⟩ ⟨v, hv⟩)
        (hsub ⟨u, hu.symm⟩ ⟨v, hv.symm⟩)

omit [IsHyperringIdentity R] in
@[simp, grind =] lemma hmul_mk (a₁ a₂ : R) (s₁ s₂ : S) :
    HyperMul.hmul (mk a₁ s₁) (mk a₂ s₂) =
      (fun w ↦ mk w (s₁ * s₂)) '' HyperMul.hmul a₁ a₂ := rfl

omit [IsHyperringIdentity R] in
lemma mem_hmul_mk_iff {a₁ a₂ : R} {s₁ s₂ : S} {z : ScalarLocalization R S} :
    z ∈ HyperMul.hmul (mk a₁ s₁) (mk a₂ s₂) ↔
      ∃ w ∈ HyperMul.hmul a₁ a₂, mk w (s₁ * s₂) = z := Iff.rfl

private lemma hmul_assoc_aux (a b c : ScalarLocalization R S) :
    Hyperop.hopRight HyperMul.hmul (HyperMul.hmul a b) c =
      Hyperop.hopLeft HyperMul.hmul a (HyperMul.hmul b c) := by
  induction a using induction_on with | h x s₁ =>
  induction b using induction_on with | h y s₂ =>
  induction c using induction_on with | h z s₃ =>
  ext w
  simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, hmul_mk, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, v, hv, rfl⟩
    have hv' : v ∈ hmulRight (HyperMul.hmul x y) z := mem_hmulRight_iff.mpr ⟨u, hu, hv⟩
    rw [hmulRight_def, MultiplicativeHyperring.hmul_assoc, ← hmulLeft_def] at hv'
    rcases mem_hmulLeft_iff.mp hv' with ⟨t, ht, hvt⟩
    refine ⟨mk t (s₂ * s₃), ⟨t, ht, rfl⟩, v, hvt, ?_⟩
    rw [mul_assoc]
  · rintro ⟨_, ⟨t, ht, rfl⟩, v, hv, rfl⟩
    have hv' : v ∈ hmulLeft x (HyperMul.hmul y z) := mem_hmulLeft_iff.mpr ⟨t, ht, hv⟩
    rw [hmulLeft_def, ← MultiplicativeHyperring.hmul_assoc, ← hmulRight_def] at hv'
    rcases mem_hmulRight_iff.mp hv' with ⟨u, hu, hvu⟩
    refine ⟨mk u (s₁ * s₂), ⟨u, hu, rfl⟩, v, hvu, ?_⟩
    rw [mul_assoc]

private lemma hmul_add_subset_aux (a b c : ScalarLocalization R S) :
    HyperMul.hmul a (b + c) ⊆
      Set.image2 (· + ·) (HyperMul.hmul a b) (HyperMul.hmul a c) := by
  induction a using induction_on with | h x s₁ =>
  induction b using induction_on with | h y s₂ =>
  induction c using induction_on with | h z s₃ =>
  rw [mk_add, hmul_mk]
  rintro _ ⟨w, hw, rfl⟩
  rcases MultiplicativeHyperring.hmul_add_subset x (S.smulElem s₃ y) (S.smulElem s₂ z) hw with
    ⟨u', hu', v', hv', rfl⟩
  rw [← S.image_smulElem_hmul_right s₃] at hu'
  rw [← S.image_smulElem_hmul_right s₂] at hv'
  rcases hu' with ⟨u, hu, rfl⟩
  rcases hv' with ⟨v, hv, rfl⟩
  refine ⟨mk u (s₁ * s₂), ⟨u, hu, rfl⟩, mk v (s₁ * s₃), ⟨v, hv, rfl⟩, ?_⟩
  dsimp only
  rw [mk_add]
  have hnum : S.smulElem (s₁ * s₃) u + S.smulElem (s₁ * s₂) v =
      S.smulElem s₁ (S.smulElem s₃ u + S.smulElem s₂ v) := by
    simp only [ScalarSubmonoid.smulElem_mul, ScalarSubmonoid.smulElem_add]
  have hden : (s₁ * s₂) * (s₁ * s₃) = s₁ * (s₁ * (s₂ * s₃)) := by ac_rfl
  rw [hnum, hden, mk_smulElem_mul]

/-- `ScalarLocalization R S` is a `CommMultiplicativeHyperring`. -/
noncomputable instance instCommMultiplicativeHyperring [HyperringZeroAbsorb R] :
    CommMultiplicativeHyperring (ScalarLocalization R S) where
  hmul_nonempty a b := by
    induction a using induction_on with | h x s₁ =>
    induction b using induction_on with | h y s₂ =>
    obtain ⟨w, hw⟩ := MultiplicativeHyperring.hmul_nonempty x y
    exact ⟨mk w (s₁ * s₂), w, hw, rfl⟩
  hmul_assoc a b c := by exact hmul_assoc_aux a b c
  hmul_add_subset a b c := by exact hmul_add_subset_aux a b c
  add_hmul_subset a b c := by
    have hcomm : ∀ p q : ScalarLocalization R S, HyperMul.hmul p q = HyperMul.hmul q p := by
      intro p q
      induction p using induction_on with | h x s₁ =>
      induction q using induction_on with | h y s₂ =>
      rw [hmul_mk, hmul_mk, CommMultiplicativeHyperring.hmul_comm x y, mul_comm s₁ s₂]
    rw [hcomm (b + c) a, hcomm b a, hcomm c a]
    exact hmul_add_subset_aux a b c
  hmul_neg a b := by
    induction a using induction_on with | h x s₁ =>
    induction b using induction_on with | h y s₂ =>
    ext z
    rw [mk_neg, hmul_mk, hmul_mk, MultiplicativeHyperring.hmul_neg]
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨mk w (s₁ * s₂), ⟨w, hw, rfl⟩, mk_neg w (s₁ * s₂)⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨-w, ⟨w, hw, rfl⟩, (mk_neg w (s₁ * s₂)).symm⟩
  neg_hmul a b := by
    induction a using induction_on with | h x s₁ =>
    induction b using induction_on with | h y s₂ =>
    ext z
    rw [mk_neg, hmul_mk, hmul_mk, MultiplicativeHyperring.neg_hmul]
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨mk w (s₁ * s₂), ⟨w, hw, rfl⟩, mk_neg w (s₁ * s₂)⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨-w, ⟨w, hw, rfl⟩, (mk_neg w (s₁ * s₂)).symm⟩
  hmul_comm a b := by
    induction a using induction_on with | h x s₁ =>
    induction b using induction_on with | h y s₂ =>
    rw [hmul_mk, hmul_mk, CommMultiplicativeHyperring.hmul_comm x y, mul_comm s₁ s₂]

/-- `ScalarLocalization R S` inherits `HyperringZeroAbsorb`. -/
instance instHyperringZeroAbsorb [HyperringZeroAbsorb R] :
    HyperringZeroAbsorb (ScalarLocalization R S) where
  zero_hmul a := by
    induction a using induction_on with | h x s =>
    rw [zero_def, hmul_mk, HyperringZeroAbsorb.zero_hmul, Set.image_singleton, mk_zero, zero_def]
  hmul_zero a := by
    induction a using induction_on with | h x s =>
    rw [zero_def, hmul_mk, HyperringZeroAbsorb.hmul_zero, Set.image_singleton, mk_zero, zero_def]

/-- `ScalarLocalization R S` inherits weak multiplicative identity `1`. -/
instance instIsHyperringIdentity : IsHyperringIdentity (ScalarLocalization R S) where
  one_mem_hmul a := by
    induction a using induction_on with | h x s =>
    rw [one_def, hmul_mk]
    refine ⟨x, IsHyperringIdentity.one_mem_hmul x, ?_⟩
    rw [one_mul]
  mem_hmul_one a := by
    induction a using induction_on with | h x s =>
    rw [one_def, hmul_mk]
    refine ⟨x, IsHyperringIdentity.mem_hmul_one x, ?_⟩
    rw [mul_one]

/-- `ScalarLocalization R S` inherits scalar multiplicative identity when `R` has it. -/
instance instIsScalarHyperringIdentity [IsScalarHyperringIdentity R] :
    IsScalarHyperringIdentity (ScalarLocalization R S) where
  one_hmul a := by
    induction a using induction_on with | h x s =>
    rw [one_def, hmul_mk, IsScalarHyperringIdentity.one_hmul, Set.image_singleton, one_mul]
  hmul_one a := by
    induction a using induction_on with | h x s =>
    rw [one_def, hmul_mk, IsScalarHyperringIdentity.hmul_one, Set.image_singleton, mul_one]

variable (R S) in
/-- Canonical good homomorphism `R → ScalarLocalization R S` (`x ↦ mk x 1`). -/
noncomputable def mkHom [HyperringZeroAbsorb R] :
    HyperringGoodHom R (ScalarLocalization R S) where
  toFun x := mk x 1
  map_zero' := mk_zero 1
  map_add' x y := by
    change mk (x + y) 1 = mk x 1 + mk y 1
    rw [mk_add, S.smulElem_one, S.smulElem_one, one_mul]
  image_hmul' x y := by rw [hmul_mk, one_mul]

@[simp, grind =] lemma mkHom_apply [HyperringZeroAbsorb R] (x : R) :
    mkHom R S x = mk x 1 := by rfl

lemma mkHom_one [HyperringZeroAbsorb R] : mkHom R S 1 = 1 := by rfl

/-- Every denominator `s : S` becomes a scalar unit in `ScalarLocalization R S`:
`mk s.1 1 ∘ mk 1 s = {1}` and `mk 1 s ∘ mk s.1 1 = {1}`. -/
lemma hmul_mkHom_inv (s : S) :
    HyperMul.hmul (mk (s : R) 1) (mk 1 s) = ({1} : Set (ScalarLocalization R S)) := by
  rw [hmul_mk, CommMultiplicativeHyperring.hmul_comm (s : R) 1, ← S.coe_one,
    S.hmul_coe_eq_singleton, S.smulElem_one, Set.image_singleton, one_mul, mk_self]

/-- Left multiplication by `mk 1 s` clears `s` from `mk (S.smulElem s x) 1`. -/
lemma mk_smulElem_one_hmul_inv (s : S) (x : R) :
    HyperMul.hmul (mk (S.smulElem s x) 1) (mk 1 s) =
      ({mk x 1} : Set (ScalarLocalization R S)) := by
  rw [hmul_mk, CommMultiplicativeHyperring.hmul_comm (S.smulElem s x) 1, ← S.coe_one,
    S.hmul_coe_eq_singleton, S.smulElem_one, Set.image_singleton, one_mul]
  congr 1
  rw [mk_eq_iff]
  refine ⟨1, ?_⟩
  simp [S.smulElem_comm]

end Core
end ScalarLocalization

/-! ### Section 3: Extension and Contraction of Hyperideals -/

namespace Hyperideal
section LocalizationContraction
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R] [One R] [IsHyperringIdentity
    R]
  [HyperringZeroAbsorb R] (S : ScalarSubmonoid R)

/-- Extension hyperideal `Iᵉ = {mk a s | a ∈ I, s ∈ S}` in `ScalarLocalization R S`. -/
def extend (I : Hyperideal R) : Hyperideal (ScalarLocalization R S) where
  carrier := {q : ScalarLocalization R S | ∃ a ∈ I, ∃ s : S, ScalarLocalization.mk a s = q}
  zero_mem' := ⟨0, I.zero_mem, 1, ScalarLocalization.mk_zero 1⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, s₁, rfl⟩ ⟨b, hb, s₂, rfl⟩
    refine ⟨S.smulElem s₂ a + S.smulElem s₁ b, I.add_mem ?_ ?_, s₁ * s₂,
      (ScalarLocalization.mk_add a b s₁ s₂).symm⟩
    · exact I.hmul_subset_left s₂.1 ha (by rw [S.hmul_coe_eq_singleton]; rfl)
    · exact I.hmul_subset_left s₁.1 hb (by rw [S.hmul_coe_eq_singleton]; rfl)
  neg_mem' := by
    rintro _ ⟨a, ha, s, rfl⟩
    exact ⟨-a, I.neg_mem ha, s, rfl⟩
  hmul_mem_left' := by
    rintro r _ ⟨a, ha, s, rfl⟩ z hzr
    obtain ⟨b, t, rfl⟩ := r.exists_mk
    rw [ScalarLocalization.hmul_mk] at hzr
    rcases hzr with ⟨w, hw, rfl⟩
    exact ⟨w, I.hmul_subset_left b ha hw, t * s, rfl⟩
  hmul_mem_right' := by
    rintro r _ ⟨a, ha, s, rfl⟩ z hzr
    obtain ⟨b, t, rfl⟩ := r.exists_mk
    rw [ScalarLocalization.hmul_mk] at hzr
    rcases hzr with ⟨w, hw, rfl⟩
    exact ⟨w, I.hmul_subset_right ha b hw, s * t, rfl⟩

/-- Membership characterization for `Hyperideal.extend`. -/
@[grind =] lemma mem_extend_iff {I : Hyperideal R} {a : R} {s : S} :
    ScalarLocalization.mk a s ∈ I.extend S ↔ ∃ u : S, S.smulElem u a ∈ I := by
  change (∃ b ∈ I, ∃ t : S, ScalarLocalization.mk b t = ScalarLocalization.mk a s) ↔ _
  constructor
  · rintro ⟨b, hb, t, hbt⟩
    rw [ScalarLocalization.mk_eq_iff] at hbt
    rcases hbt with ⟨u, hu⟩
    refine ⟨u * t, ?_⟩
    rw [S.smulElem_mul, ← hu, ← S.smulElem_mul u s b]
    exact I.hmul_subset_left (u * s : S).1 hb (by rw [S.hmul_coe_eq_singleton]; rfl)
  · rintro ⟨u, hu⟩
    exact ⟨S.smulElem u a, hu, u * s, ScalarLocalization.mk_smulElem_mul u a s⟩

/-- Extension-contraction identity for any hyperideal of `ScalarLocalization R S`. -/
theorem extend_comap_mkHom (J : Hyperideal (ScalarLocalization R S)) :
    (J.comap (ScalarLocalization.mkHom R S)).extend S = J := by
  apply SetLike.ext
  intro q
  obtain ⟨a, s, rfl⟩ := q.exists_mk
  constructor
  · intro h
    rw [mem_extend_iff] at h
    rcases h with ⟨u, hu⟩
    rw [mem_comap_iff, ScalarLocalization.mkHom_apply] at hu
    have hprod :
        HyperMul.hmul (ScalarLocalization.mk (S.smulElem u a) 1)
          (ScalarLocalization.mk 1 (u * s)) ⊆ (J : Set (ScalarLocalization R S)) :=
      J.hmul_subset_right hu _
    apply hprod
    rw [ScalarLocalization.hmul_mk, CommMultiplicativeHyperring.hmul_comm (S.smulElem u a) 1,
      ← S.coe_one, S.hmul_coe_eq_singleton, S.smulElem_one, Set.image_singleton, one_mul]
    rw [ScalarLocalization.mk_smulElem_mul u a s]
    rfl
  · intro haJ
    have ha_comap : S.smulElem 1 a ∈ J.comap (ScalarLocalization.mkHom R S) := by
      rw [mem_comap_iff, ScalarLocalization.mkHom_apply, S.smulElem_one]
      have hprod : HyperMul.hmul (ScalarLocalization.mk a s) (ScalarLocalization.mk (s : R) 1) ⊆
          (J : Set (ScalarLocalization R S)) :=
        J.hmul_subset_right haJ _
      apply hprod
      rw [ScalarLocalization.hmul_mk, S.coe_hmul_eq_singleton a s, Set.image_singleton, mul_one]
      rw [Set.mem_singleton_iff, ScalarLocalization.mk_eq_iff]
      exact ⟨1, by simp [S.smulElem_comm]⟩
    exact (mem_extend_iff S).mpr ⟨1, ha_comap⟩

/-- Contraction of extension recovers `I` whenever `I` is closed under dividing by `S`. -/
theorem comap_mkHom_extend_of_colon {I : Hyperideal R}
    (hclosed : ∀ s ∈ S, ∀ x : R, HyperMul.hmul s x ⊆ (I : Set R) → x ∈ I) :
    (I.extend S).comap (ScalarLocalization.mkHom R S) = I := by
  apply le_antisymm
  · intro x hx
    rw [mem_comap_iff, ScalarLocalization.mkHom_apply, mem_extend_iff] at hx
    rcases hx with ⟨u, hu⟩
    exact hclosed u.1 u.2 x (by rw [S.hmul_coe_eq_singleton, Set.singleton_subset_iff]; exact hu)
  · intro x hx
    rw [mem_comap_iff, ScalarLocalization.mkHom_apply, mem_extend_iff]
    exact ⟨1, by rw [S.smulElem_one]; exact hx⟩

/-- Exact characterization of contracted hyperideals from `ScalarLocalization R S`:
`I = J.comap mkHom` iff `s ∘ x ⊆ I → x ∈ I` for all `s ∈ S, x ∈ R`. -/
theorem exists_comap_mkHom_eq_iff (I : Hyperideal R) :
    (∃ J : Hyperideal (ScalarLocalization R S), J.comap (ScalarLocalization.mkHom R S) = I) ↔
      ∀ s ∈ S, ∀ x : R, HyperMul.hmul s x ⊆ (I : Set R) → x ∈ I := by
  constructor
  · rintro ⟨J, rfl⟩ s hs x hsx
    rw [mem_comap_iff, ScalarLocalization.mkHom_apply]
    let s₀ : S := ⟨s, hs⟩
    have hmem : S.smulElem s₀ x ∈ J.comap (ScalarLocalization.mkHom R S) :=
      hsx (by rw [S.hmul_coe_eq_singleton s₀ x]; rfl)
    rw [mem_comap_iff, ScalarLocalization.mkHom_apply] at hmem
    have hprod :
        HyperMul.hmul (ScalarLocalization.mk (S.smulElem s₀ x) 1)
          (ScalarLocalization.mk 1 s₀) ⊆ (J : Set (ScalarLocalization R S)) :=
      J.hmul_subset_right hmem _
    apply hprod
    rw [ScalarLocalization.mk_smulElem_one_hmul_inv s₀ x]
    rfl
  · intro hclosed
    exact ⟨I.extend S, comap_mkHom_extend_of_colon S hclosed⟩

end LocalizationContraction
end Hyperideal

/-! ### Section 4: Discrete Ring Localization Correspondence -/

namespace DiscreteMulHyper
section LocalizationBridge
variable {A : Type*} [CommRing A]

/-- Lift any submonoid `S : Submonoid A` to a `ScalarSubmonoid (DiscreteMulHyper A)`. -/
@[expose] def scalarSubmonoid (S : Submonoid A) : ScalarSubmonoid (DiscreteMulHyper A) where
  carrier := {x : DiscreteMulHyper A | x.val ∈ S}
  one_mem' := S.one_mem
  hmul_singleton' _ x := ⟨⟨_ * x.val⟩, hmul_mk _ _⟩
  hmul_mem' {s t} hs ht z hz := by
    rw [hmul_mk, Set.mem_singleton_iff, DiscreteMulHyper.ext_iff] at hz
    rw [Set.mem_ofPred_eq, hz]
    exact S.mul_mem hs ht

@[simp, grind =] lemma mem_scalarSubmonoid_iff {S : Submonoid A} {x : DiscreteMulHyper A} :
    x ∈ scalarSubmonoid S ↔ x.val ∈ S := Iff.rfl

@[simp, grind =] lemma smulElem_scalarSubmonoid (S : Submonoid A) (s : scalarSubmonoid S)
    (x : DiscreteMulHyper A) : (scalarSubmonoid S).smulElem s x = ⟨s.1.val * x.val⟩ := by
  rw [ScalarSubmonoid.smulElem_eq_iff, hmul_mk]

/-- Canonical hyperring isomorphism between
`ScalarLocalization (DiscreteMulHyper A) (scalarSubmonoid S)` and
`DiscreteMulHyper (Localization S)`. -/
noncomputable def localizationEquiv (S : Submonoid A) :
    HyperringEquiv (ScalarLocalization (DiscreteMulHyper A) (scalarSubmonoid S))
      (DiscreteMulHyper (Localization S)) where
  toFun := Quotient.lift (fun p ↦ ⟨Localization.mk p.1.val ⟨p.2.1.val, p.2.2⟩⟩)
    fun ⟨⟨a₁⟩, ⟨⟨s₁⟩, hs₁⟩⟩ ⟨⟨a₂⟩, ⟨⟨s₂⟩, hs₂⟩⟩ ⟨⟨⟨u⟩, hu⟩, heq⟩ ↦ by
      dsimp only at heq
      simp only [smulElem_scalarSubmonoid, DiscreteMulHyper.ext_iff] at heq
      apply DiscreteMulHyper.ext
      dsimp only
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨⟨u, hu⟩, heq⟩
  invFun q := Localization.liftOn q.val (fun a s ↦ ScalarLocalization.mk ⟨a⟩ ⟨⟨s.1⟩, s.2⟩)
    (fun {a₁ a₂} {s₁ s₂} h ↦ by
      rw [Localization.r_iff_exists] at h
      rcases h with ⟨⟨u, hu⟩, heq⟩
      rw [ScalarLocalization.mk_eq_iff]
      refine ⟨⟨⟨u⟩, hu⟩, ?_⟩
      simp only [smulElem_scalarSubmonoid, DiscreteMulHyper.ext_iff]
      exact heq)
  left_inv q := by
    induction q using ScalarLocalization.induction_on with | h a s =>
    rcases a with ⟨a⟩; rcases s with ⟨⟨s⟩, hs⟩
    change Localization.liftOn (Localization.mk a ⟨s, hs⟩) _ _ = _
    rw [Localization.liftOn_mk]
  right_inv q := by
    rcases q with ⟨q⟩
    induction q using Localization.induction_on with | H p =>
    rcases p with ⟨a, s⟩
    apply DiscreteMulHyper.ext
    dsimp only
    rw [Localization.liftOn_mk]
    rfl
  map_add' x y := by
    induction x using ScalarLocalization.induction_on with | h a₁ s₁ =>
    induction y using ScalarLocalization.induction_on with | h a₂ s₂ =>
    rcases a₁ with ⟨a₁⟩; rcases a₂ with ⟨a₂⟩
    rcases s₁ with ⟨⟨s₁⟩, hs₁⟩; rcases s₂ with ⟨⟨s₂⟩, hs₂⟩
    apply DiscreteMulHyper.ext
    change Localization.mk ((scalarSubmonoid S).smulElem ⟨⟨s₂⟩, hs₂⟩ ⟨a₁⟩ +
        (scalarSubmonoid S).smulElem ⟨⟨s₁⟩, hs₁⟩ ⟨a₂⟩).val _ =
      Localization.mk a₁ ⟨s₁, hs₁⟩ + Localization.mk a₂ ⟨s₂, hs₂⟩
    rw [Localization.add_mk, smulElem_scalarSubmonoid, smulElem_scalarSubmonoid]
    congr 1
    · dsimp only [val_add]; ring
    · apply Subtype.ext
      simp [ScalarSubmonoid.coe_mul]
  image_hmul' x y := by
    induction x using ScalarLocalization.induction_on with | h a₁ s₁ =>
    induction y using ScalarLocalization.induction_on with | h a₂ s₂ =>
    rcases a₁ with ⟨a₁⟩; rcases a₂ with ⟨a₂⟩
    rcases s₁ with ⟨⟨s₁⟩, hs₁⟩; rcases s₂ with ⟨⟨s₂⟩, hs₂⟩
    have hq : ∀ (b : A) (t : scalarSubmonoid S),
        (Quotient.lift (fun p ↦ (⟨Localization.mk p.1.val ⟨p.2.1.val, p.2.2⟩⟩ :
          DiscreteMulHyper (Localization S))) (fun ⟨⟨x₁⟩, ⟨⟨u₁⟩, hu₁⟩⟩ ⟨⟨x₂⟩, ⟨⟨u₂⟩, hu₂⟩⟩
            ⟨⟨⟨v⟩, hv⟩, heq⟩ ↦ by
            dsimp only at heq
            simp only [smulElem_scalarSubmonoid, DiscreteMulHyper.ext_iff] at heq
            apply DiscreteMulHyper.ext
            dsimp only
            rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨⟨v, hv⟩, heq⟩) (ScalarLocalization.mk ⟨b⟩ t)) =
          ⟨Localization.mk b ⟨t.1.val, t.2⟩⟩ := fun _ _ ↦ rfl
    rw [ScalarLocalization.hmul_mk, hq, hq, hmul_mk, hmul_mk]
    ext ⟨z⟩
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨⟨w⟩, hw, rfl⟩, hzq⟩
      rw [hq, DiscreteMulHyper.ext_iff] at hzq
      rw [Set.mem_singleton_iff, DiscreteMulHyper.ext_iff] at hw
      rw [DiscreteMulHyper.ext_iff]
      dsimp only at hw hzq ⊢
      rw [← hzq, Localization.mk_mul, hw]
      congr 1
      apply Subtype.ext
      simp [ScalarSubmonoid.coe_mul]
    · intro hz
      rw [DiscreteMulHyper.ext_iff] at hz
      dsimp only at hz
      refine ⟨ScalarLocalization.mk ⟨a₁ * a₂⟩
          ((⟨(⟨s₁⟩ : DiscreteMulHyper A), hs₁⟩ : scalarSubmonoid S) *
            (⟨(⟨s₂⟩ : DiscreteMulHyper A), hs₂⟩ : scalarSubmonoid S)),
        ⟨⟨a₁ * a₂⟩, rfl, rfl⟩, ?_⟩
      rw [hq, DiscreteMulHyper.ext_iff]
      dsimp only
      rw [hz, Localization.mk_mul]
      congr 1
      apply Subtype.ext
      simp [ScalarSubmonoid.coe_mul]

@[simp, grind =] lemma localizationEquiv_mk (S : Submonoid A) (a : A) (s : S) :
    localizationEquiv S (ScalarLocalization.mk ⟨a⟩ ⟨⟨s.1⟩, s.2⟩) = ⟨Localization.mk a s⟩ := by rfl

lemma localizationEquiv_mkHom (S : Submonoid A) (a : A) :
    localizationEquiv S (ScalarLocalization.mkHom (DiscreteMulHyper A) (scalarSubmonoid S) ⟨a⟩) =
      ⟨algebraMap A (Localization S) a⟩ := by
  rw [ScalarLocalization.mkHom_apply]
  change localizationEquiv S (ScalarLocalization.mk ⟨a⟩ ⟨⟨1⟩, S.one_mem⟩) = _
  have h1 : (⟨⟨1⟩, S.one_mem⟩ : scalarSubmonoid S) = ⟨⟨(1 : S).1⟩, (1 : S).2⟩ := rfl
  rw [h1, localizationEquiv_mk, Localization.mk_one_eq_algebraMap]

end LocalizationBridge
end DiscreteMulHyper

end PaperLib.Hyperring

end
