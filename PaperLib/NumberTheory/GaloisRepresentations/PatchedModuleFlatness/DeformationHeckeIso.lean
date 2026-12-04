module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.TensorProduct.Free

/-!
# Patched Deformation-to-Hecke Isomorphisms and Base-Level Augmentation Descent

Graduate-textbook formalization of the commutative-algebraic core of Taylor--Wiles--Diamond
patching and base-level modularity $R_{\mathcal{S}} \xrightarrow{\sim} T_{\mathcal{S}}$ on genuine
Mathlib Krull-dimension, support-dimension, algebra, and module carriers, following:

* F. Diamond (1997), *The Taylor-Wiles method for modules*, Invent. Math. **128**, 379–391
  (Theorem 2.4);
* R. Taylor and A. Wiles (1995), *Ring-theoretic properties of certain Hecke algebras*, Ann. of
  Math. **141**, 553–572 (Theorem 1 and §3);
* H. Matsumura (1986), *Commutative Ring Theory*, Cambridge Univ. Press (§5 and §13, Krull
  Dimension and Integral Extensions).

## Source correspondence

* Companion TeX: `DeformationHeckeIso.tex` (`\label{sec:dhi-deformation-hecke-iso}`):
  - `\label{lem:dhi-quotient-krull-lt}`, `\label{thm:dhi-diamond-faithfulness}`,
    `\label{prop:dhi-regular-jacobson-lower-bound}`, `\label{prop:dhi-support-transfer}`:
    `ringKrullDim_quotient_lt_of_ne_bot`, `ringKrullDim_quotient_lt_of_finiteRingKrullDim`,
    `annihilator_eq_bot_of_krullDim_le_supportDim`,
    `supportDim_eq_ringKrullDim_of_krullDim_le_supportDim`,
    `faithfulSMul_of_krullDim_le_supportDim`, `nontrivial_of_krullDim_le_supportDim`,
    `supportDim_add_length_eq_of_isRegular_jacobson`, `le_supportDim_of_isRegular_jacobson`,
    `ringKrullDim_eq_of_injective_of_isIntegral`, `supportDim_eq_of_surjective_smul`,
    `le_supportDim_of_surjective_smul`, `supportDim_eq_of_finite_algebra`,
    `le_supportDim_of_finite_algebra`, `le_supportDim_of_isRegular_jacobson_finite_algebra`.
  - `\label{def:dhi-patched-tower}`, `\label{lem:dhi-patched-tower-basic}`,
    `\label{thm:dhi-patched-bijective}`, `\label{cor:dhi-patched-alg-equiv}`:
    `PatchedDeformationHeckeTower` and patched isomorphisms `presEquiv`, `heckeEquiv`,
    `patchedDeformationHeckeAlgEquiv`, `patchedAlgEquivOfRegularSequence`.
  - `\label{def:dhi-base-specialization}`, `\label{thm:dhi-base-free-regime}`,
    `\label{lem:dhi-cayley-hamilton-pow-mem}`, `\label{thm:dhi-base-nilradical-reduced}`:
    `BaseSpecializationTower`, Taylor--Wiles free descent `baseLevelFreeAlgEquiv`,
    Cayley--Hamilton determinant trick, and Diamond nilradical/reduced descent
    `baseLevelAlgEquiv`, `diamondPatchedToBaseAlgEquiv`.
  - `\label{prop:dhi-powerseries-witnesses}`, `\label{prop:dhi-polynomial-witnesses}`,
    `\label{thm:dhi-excess-generator-counterexample}`: power-series and polynomial witnesses and
    excess-generator sharpness `defect_excess_generator_non_isomorphism`.
-/

@[expose] public section

open Ideal Module Polynomial
open scoped nonZeroDivisors Pointwise TensorProduct

namespace NumberTheory.GaloisRepresentations.PatchedModuleFlatness.DeformationHeckeIso

/-! ### 1. Domain Quotient Krull-Dimension Drop and Support-Dimension Faithfulness -/

private lemma withBot_lt_of_add_one_le_nat {q : WithBot ℕ∞} {d : ℕ}
    (hle : q + 1 ≤ (d : WithBot ℕ∞)) : q < (d : WithBot ℕ∞) := by
  cases q with
  | bot => exact WithBot.bot_lt_coe (d : ℕ∞)
  | coe e =>
    cases e with
    | top =>
      have htop : (⊤ : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by simpa using hle
      have hlt : (d : WithBot ℕ∞) < ((d + 1 : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast Nat.lt_succ_self d
      exact absurd (hlt.trans_le (le_top.trans htop)) (lt_irrefl _)
    | coe k =>
      have hk : ((k + 1 : ℕ) : WithBot ℕ∞) ≤ ((d : ℕ) : WithBot ℕ∞) := by
        simpa [← WithBot.coe_add] using hle
      have hnat : k + 1 ≤ d := by exact_mod_cast hk
      have hlt : k < d := Nat.lt_of_succ_le hnat
      exact_mod_cast hlt

/-- Strict Krull-dimension drop modulo any nonzero ideal of a finite-dimensional integral domain
(`\label{lem:dhi-quotient-krull-lt}`, Matsumura 1986, §5). -/
theorem ringKrullDim_quotient_lt_of_ne_bot {A : Type*} [CommRing A] [IsDomain A]
    {d : ℕ} (hd : ringKrullDim A = (d : WithBot ℕ∞)) {I : Ideal A} (hI : I ≠ ⊥) :
    ringKrullDim (A ⧸ I) < ringKrullDim A := by
  obtain ⟨r, hrI, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hr_nzd : r ∈ A⁰ := mem_nonZeroDivisors_of_ne_zero hr0
  have hspan_le : Ideal.span {r} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hrI
  have hquot_le : ringKrullDim (A ⧸ I) ≤ ringKrullDim (A ⧸ Ideal.span {r}) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hspan_le)
      (Ideal.Quotient.factor_surjective hspan_le)
  have hsucc_le : ringKrullDim (A ⧸ I) + 1 ≤ ringKrullDim A :=
    le_trans (add_le_add_left hquot_le 1) (ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr_nzd)
  rw [hd] at hsucc_le ⊢
  exact withBot_lt_of_add_one_le_nat hsucc_le

/-- Typeclass formulation of strict Krull-dimension drop (`\label{lem:dhi-quotient-krull-lt}`). -/
theorem ringKrullDim_quotient_lt_of_finiteRingKrullDim {A : Type*} [CommRing A] [IsDomain A]
    [FiniteRingKrullDim A] {I : Ideal A} (hI : I ≠ ⊥) :
    ringKrullDim (A ⧸ I) < ringKrullDim A := by
  have hne_bot : ringKrullDim A ≠ ⊥ := ringKrullDim_ne_bot
  have hne_top : ringKrullDim A ≠ ⊤ := ringKrullDim_ne_top
  cases hdim : ringKrullDim A with
  | bot => exact absurd hdim hne_bot
  | coe e =>
    cases e with
    | top => exact absurd hdim hne_top
    | coe d =>
      rw [← hdim]
      exact ringKrullDim_quotient_lt_of_ne_bot (hdim.trans (by norm_cast)) hI

/-- **Diamond's Support-Dimension Faithfulness Criterion** (`\label{thm:dhi-diamond-faithfulness}`,
Diamond 1997, Theorem 2.4): if `ringKrullDim A = d` and `ringKrullDim A ≤ Module.supportDim A M`
for finitely generated `M` over an integral domain `A`, then `Module.annihilator A M = ⊥`. -/
theorem annihilator_eq_bot_of_krullDim_le_supportDim {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] {d : ℕ}
    (hd : ringKrullDim A = (d : WithBot ℕ∞)) (hdim : ringKrullDim A ≤ Module.supportDim A M) :
    Module.annihilator A M = ⊥ := by
  by_contra hann_ne
  have hlt : ringKrullDim (A ⧸ Module.annihilator A M) < ringKrullDim A :=
    ringKrullDim_quotient_lt_of_ne_bot hd hann_ne
  rw [← Module.supportDim_eq_ringKrullDim_quotient_annihilator A M] at hlt
  exact (not_lt_of_ge hdim) hlt

/-- Equality `Module.supportDim A M = ringKrullDim A` from `ringKrullDim A ≤ Module.supportDim A M`
(`\label{thm:dhi-diamond-faithfulness}`). -/
theorem supportDim_eq_ringKrullDim_of_krullDim_le_supportDim {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (hdim : ringKrullDim A ≤ Module.supportDim A M) :
    Module.supportDim A M = ringKrullDim A :=
  le_antisymm (Module.supportDim_le_ringKrullDim A M) hdim

/-- Faithfulness `FaithfulSMul A M` from Diamond's support-dimension criterion
(`\label{thm:dhi-diamond-faithfulness}`). -/
theorem faithfulSMul_of_krullDim_le_supportDim {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] {d : ℕ}
    (hd : ringKrullDim A = (d : WithBot ℕ∞)) (hdim : ringKrullDim A ≤ Module.supportDim A M) :
    FaithfulSMul A M :=
  Module.annihilator_eq_bot.mp (annihilator_eq_bot_of_krullDim_le_supportDim hd hdim)

/-- Nontriviality `Nontrivial M` whenever `(d : WithBot ℕ∞) ≤ Module.supportDim A M`
(`\label{thm:dhi-diamond-faithfulness}`). -/
theorem nontrivial_of_krullDim_le_supportDim {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] {d : ℕ} (hdim : (d : WithBot ℕ∞) ≤ Module.supportDim A M) :
    Nontrivial M := by
  apply (Module.supportDim_ne_bot_iff_nontrivial A M).mp
  intro hbot
  rw [hbot] at hdim
  exact not_lt_of_ge hdim (WithBot.bot_lt_coe (d : ℕ∞))

/-- Exact additive support-dimension formula along an `M`-regular sequence in `Ring.jacobson S`
(`\label{prop:dhi-regular-jacobson-lower-bound}`). -/
theorem supportDim_add_length_eq_of_isRegular_jacobson {S : Type*} [CommRing S]
    [IsNoetherianRing S] {M : Type*} [AddCommGroup M] [Module S M] [Module.Finite S M]
    (rs : List S) (hreg : RingTheory.Sequence.IsRegular M rs)
    (hjac : ∀ x ∈ rs, x ∈ Ring.jacobson S) :
    Module.supportDim S (M ⧸ Ideal.ofList rs • (⊤ : Submodule S M)) + rs.length =
      Module.supportDim S M := by
  induction rs generalizing M with
  | nil =>
    rw [Ideal.ofList_nil, Submodule.bot_smul]
    simpa using Module.supportDim_eq_of_equiv (Submodule.quotEquivOfEqBot ⊥ rfl)
  | cons x rs' ih =>
    have hx_reg : IsSMulRegular M x :=
      ((RingTheory.Sequence.isRegular_cons_iff M x rs').mp hreg).1
    have hrs'_reg : RingTheory.Sequence.IsRegular (QuotSMulTop x M) rs' :=
      ((RingTheory.Sequence.isRegular_cons_iff M x rs').mp hreg).2
    have hx_jac : x ∈ (Module.annihilator S M).jacobson :=
      (Module.annihilator S M).ringJacobson_le_jacobson (hjac x List.mem_cons_self)
    have hrs'_jac : ∀ y ∈ rs', y ∈ Ring.jacobson S :=
      fun y hy => hjac y (List.mem_cons_of_mem x hy)
    have heq_quot :
        Module.supportDim S (M ⧸ Ideal.ofList (x :: rs') • (⊤ : Submodule S M)) =
          Module.supportDim S
            (QuotSMulTop x M ⧸ Ideal.ofList rs' • (⊤ : Submodule S (QuotSMulTop x M))) :=
      Module.supportDim_eq_of_equiv (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs')
    have hstep : Module.supportDim S (QuotSMulTop x M) + 1 = Module.supportDim S M :=
      Module.supportDim_quotSMulTop_succ_eq_supportDim_mem_jacobson hx_reg hx_jac
    have hih := ih hrs'_reg hrs'_jac
    calc
      Module.supportDim S (M ⧸ Ideal.ofList (x :: rs') • (⊤ : Submodule S M)) +
          (x :: rs').length
        = (Module.supportDim S
            (QuotSMulTop x M ⧸ Ideal.ofList rs' • (⊤ : Submodule S (QuotSMulTop x M))) +
              rs'.length) + 1 := by
            rw [heq_quot, List.length_cons, Nat.cast_add, Nat.cast_one, add_assoc]
      _ = Module.supportDim S (QuotSMulTop x M) + 1 := by rw [hih]
      _ = Module.supportDim S M := hstep

/-- **Regular-Sequence Support-Dimension Lower Bound**
(`\label{prop:dhi-regular-jacobson-lower-bound}`): an `M`-regular sequence `rs` in
`Ring.jacobson S` forces `(rs.length : WithBot ℕ∞) ≤ Module.supportDim S M`. -/
theorem le_supportDim_of_isRegular_jacobson {S : Type*} [CommRing S] [IsNoetherianRing S]
    {M : Type*} [AddCommGroup M] [Module S M] [Module.Finite S M]
    (rs : List S) (hreg : RingTheory.Sequence.IsRegular M rs)
    (hjac : ∀ x ∈ rs, x ∈ Ring.jacobson S) :
    (rs.length : WithBot ℕ∞) ≤ Module.supportDim S M := by
  have _ : Nontrivial (M ⧸ Ideal.ofList rs • (⊤ : Submodule S M)) :=
    hreg.quot_ofList_smul_nontrivial ⊤
  have _ : Nonempty (Module.support S (M ⧸ Ideal.ofList rs • (⊤ : Submodule S M))) :=
    Module.nonempty_support_of_nontrivial.to_subtype
  have hnonneg : 0 ≤ Module.supportDim S (M ⧸ Ideal.ofList rs • (⊤ : Submodule S M)) :=
    Order.krullDim_nonneg
  calc
    (rs.length : WithBot ℕ∞) = 0 + (rs.length : WithBot ℕ∞) := (zero_add _).symm
    _ ≤ Module.supportDim S (M ⧸ Ideal.ofList rs • (⊤ : Submodule S M)) + rs.length :=
        add_le_add_left hnonneg (rs.length : WithBot ℕ∞)
    _ = Module.supportDim S M :=
        supportDim_add_length_eq_of_isRegular_jacobson rs hreg hjac

/-! #### Support-dimension invariance along integral and surjective actions -/

private lemma ringKrullDim_eq_of_algebra_isIntegral_injective {B B' : Type*}
    [CommRing B] [CommRing B'] [Algebra B B'] [Algebra.IsIntegral B B']
    (hinj : Function.Injective (algebraMap B B')) :
    ringKrullDim B = ringKrullDim B' := by
  have h_le : ringKrullDim B' ≤ ringKrullDim B :=
    Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B B')) fun P Q hPQ =>
      Ideal.IsIntegral.under_lt_under (R := B) (I := P.asIdeal) (J := Q.asIdeal) hPQ
  refine le_antisymm ?_ h_le
  cases subsingleton_or_nontrivial B with
  | inl _ =>
    rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  | inr hntB =>
    have hntB' : Nontrivial B' := Function.Injective.nontrivial hinj
    have _ : Nonempty (PrimeSpectrum B) := PrimeSpectrum.nonempty_iff_nontrivial.mpr hntB
    have _ : Nonempty (PrimeSpectrum B') := PrimeSpectrum.nonempty_iff_nontrivial.mpr hntB'
    rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
    refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
    have hunder : Ideal.under B (⊥ : Ideal B') ≤ (RelSeries.head l).asIdeal := by
      change Ideal.comap (algebraMap B B') ⊥ ≤ (RelSeries.head l).asIdeal
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
      exact bot_le
    obtain ⟨P, -, _, hPover⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (RelSeries.head l).asIdeal (⊥ : Ideal B') hunder
    have _ : P.LiesOver (RelSeries.head l).asIdeal := ⟨hPover.symm⟩
    obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp (R := B) (S := B') l P
    rw [← hlen]
    exact le_iSup (fun L' : LTSeries (PrimeSpectrum B') => (L'.length : ℕ∞)) L

/-- Krull-dimension equality along an injective integral ring homomorphism
(`\label{prop:dhi-support-transfer}`, Matsumura 1986, §9). -/
theorem ringKrullDim_eq_of_injective_of_isIntegral {B B' : Type*} [CommRing B] [CommRing B']
    (f : B →+* B') (hinj : Function.Injective f) (hint : f.IsIntegral) :
    ringKrullDim B = ringKrullDim B' := by
  let _ : Algebra B B' := f.toAlgebra
  have _ : Algebra.IsIntegral B B' := ⟨hint⟩
  exact ringKrullDim_eq_of_algebra_isIntegral_injective hinj

private lemma annihilator_eq_comap_of_smul {S A M : Type*} [CommRing S] [CommRing A]
    [AddCommGroup M] [Module S M] [Module A M] (f : S →+* A)
    (hsmul : ∀ (s : S) (m : M), s • m = f s • m) :
    Module.annihilator S M = Ideal.comap f (Module.annihilator A M) := by
  ext s
  simp only [Ideal.mem_comap, Module.mem_annihilator, hsmul]

private lemma module_finite_of_surjective_smul {S A M : Type*} [CommRing S] [CommRing A]
    [AddCommGroup M] [Module S M] [Module A M] [Module.Finite A M] (f : S →+* A)
    (hf : Function.Surjective f) (hsmul : ∀ (s : S) (m : M), s • m = f s • m) :
    Module.Finite S M := by
  obtain ⟨t, ht⟩ := (Module.finite_def (R := A) (M := M)).mp inferInstance
  refine (Module.finite_def (R := S) (M := M)).mpr ⟨t, ?_⟩
  rw [eq_top_iff]
  intro m _
  have hmA : m ∈ Submodule.span A (t : Set M) := by
    rw [ht]
    exact Submodule.mem_top
  refine Submodule.span_induction (fun _ hx => Submodule.subset_span hx) (Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy) ?_ hmA
  intro a x _ hx
  obtain ⟨s, rfl⟩ := hf a
  rw [← hsmul s x]
  exact Submodule.smul_mem _ s hx

/-- Support-dimension invariance along a surjective ring homomorphism `f : S →+* A` acting
compatibly on finitely generated `M` (`\label{prop:dhi-support-transfer}`). -/
theorem supportDim_eq_of_surjective_smul {S A M : Type*} [CommRing S] [CommRing A]
    [AddCommGroup M] [Module S M] [Module A M] [Module.Finite A M] (f : S →+* A)
    (hf : Function.Surjective f) (hsmul : ∀ (s : S) (m : M), s • m = f s • m) :
    Module.supportDim S M = Module.supportDim A M := by
  have _ : Module.Finite S M := module_finite_of_surjective_smul f hf hsmul
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator S M,
    Module.supportDim_eq_ringKrullDim_quotient_annihilator A M]
  have hann := annihilator_eq_comap_of_smul f hsmul
  let φ : S →+* A ⧸ Module.annihilator A M :=
    (Ideal.Quotient.mk (Module.annihilator A M)).comp f
  have hφ_surj : Function.Surjective φ := (Ideal.Quotient.mk_surjective).comp hf
  have hφ_ker : RingHom.ker φ = Module.annihilator S M := by
    ext s
    simp only [φ, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hann,
      Ideal.mem_comap]
  exact ringKrullDim_eq_of_ringEquiv
    ((Ideal.quotEquivOfEq hφ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj))

/-- Transfer of support-dimension lower bounds along a surjective scalar action `f : S →+* A`
(`\label{prop:dhi-support-transfer}`). -/
theorem le_supportDim_of_surjective_smul {S A M : Type*} [CommRing S] [CommRing A]
    [AddCommGroup M] [Module S M] [Module A M] [Module.Finite A M] (f : S →+* A)
    (hf : Function.Surjective f) (hsmul : ∀ (s : S) (m : M), s • m = f s • m)
    {b : WithBot ℕ∞} (hb : b ≤ Module.supportDim S M) :
    b ≤ Module.supportDim A M := by
  rwa [← supportDim_eq_of_surjective_smul f hf hsmul]

/-- Support-dimension invariance along a module-finite algebra `S → A`
(`\label{prop:dhi-support-transfer}`). -/
theorem supportDim_eq_of_finite_algebra {S A M : Type*} [CommRing S] [CommRing A]
    [Algebra S A] [Module.Finite S A] [AddCommGroup M] [Module S M] [Module A M]
    [IsScalarTower S A M] [Module.Finite A M] :
    Module.supportDim S M = Module.supportDim A M := by
  have _ : Module.Finite S M := Module.Finite.trans (R := S) A M
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator S M,
    Module.supportDim_eq_ringKrullDim_quotient_annihilator A M]
  have hann : Module.annihilator S M = Ideal.comap (algebraMap S A) (Module.annihilator A M) :=
    annihilator_eq_comap_of_smul (algebraMap S A)
      (fun s m => (IsScalarTower.algebraMap_smul A s m).symm)
  let ψ : (S ⧸ Module.annihilator S M) →+* (A ⧸ Module.annihilator A M) :=
    Ideal.quotientMap (Module.annihilator A M) (algebraMap S A) (le_of_eq hann)
  have hψ_inj : Function.Injective ψ := by
    refine (RingHom.injective_iff_ker_eq_bot ψ).mpr (eq_bot_iff.mpr fun q hq => ?_)
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [RingHom.mem_ker, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hq
    rwa [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, hann]
  have hψ_int : ψ.IsIntegral := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hp_monic, hp_eval⟩ := IsIntegral.of_finite S a
    refine ⟨p.map (Ideal.Quotient.mk (Module.annihilator S M)),
      hp_monic.map (Ideal.Quotient.mk (Module.annihilator S M)), ?_⟩
    have hcomp :
        ψ.comp (Ideal.Quotient.mk (Module.annihilator S M)) =
          (Ideal.Quotient.mk (Module.annihilator A M)).comp (algebraMap S A) :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hp_eval, map_zero]
  exact ringKrullDim_eq_of_injective_of_isIntegral ψ hψ_inj hψ_int

/-- Transfer of support-dimension lower bounds along a module-finite algebra `S → A`
(`\label{prop:dhi-support-transfer}`). -/
theorem le_supportDim_of_finite_algebra {S A M : Type*} [CommRing S] [CommRing A]
    [Algebra S A] [Module.Finite S A] [AddCommGroup M] [Module S M] [Module A M]
    [IsScalarTower S A M] [Module.Finite A M] {b : WithBot ℕ∞}
    (hb : b ≤ Module.supportDim S M) :
    b ≤ Module.supportDim A M := by
  rwa [← supportDim_eq_of_finite_algebra (S := S) (A := A) (M := M)]

/-- Combined regular-sequence lower bound transferred along a module-finite algebra `S → A`
(`\label{prop:dhi-support-transfer}`). -/
theorem le_supportDim_of_isRegular_jacobson_finite_algebra {S A M : Type*}
    [CommRing S] [IsNoetherianRing S] [CommRing A] [Algebra S A] [Module.Finite S A]
    [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower S A M] [Module.Finite A M]
    (rs : List S) (hreg : RingTheory.Sequence.IsRegular M rs)
    (hjac : ∀ x ∈ rs, x ∈ Ring.jacobson S) :
    (rs.length : WithBot ℕ∞) ≤ Module.supportDim A M := by
  have _ : Module.Finite S M := Module.Finite.trans (R := S) A M
  exact le_supportDim_of_finite_algebra (A := A)
    (le_supportDim_of_isRegular_jacobson rs hreg hjac)

/-! ### 2. Patched Deformation-to-Hecke Isomorphisms -/

/-- A **patched deformation-to-Hecke tower** (`\label{def:dhi-patched-tower}`, Taylor--Wiles 1995,
§3; Diamond 1997, §2) over `O` carries surjective `O`-algebra maps `pres : A_inf →ₐ[O] R_inf` and
`modMap : R_inf →ₐ[O] T_inf` acting compatibly on a finitely generated faithful `T_inf`-module
`M_inf`. -/
structure PatchedDeformationHeckeTower (O A_inf R_inf T_inf M_inf : Type*)
    [CommRing O] [CommRing A_inf] [CommRing R_inf] [CommRing T_inf]
    [Algebra O A_inf] [Algebra O R_inf] [Algebra O T_inf]
    [AddCommGroup M_inf] [Module A_inf M_inf] [Module R_inf M_inf] [Module T_inf M_inf]
    [Module.Finite T_inf M_inf] [FaithfulSMul T_inf M_inf] where
  /-- Surjective power-series presentation `A_inf →ₐ[O] R_inf`. -/
  pres : A_inf →ₐ[O] R_inf
  /-- Surjectivity of `pres`. -/
  pres_surjective : Function.Surjective pres
  /-- Surjective modularity homomorphism `R_inf →ₐ[O] T_inf`. -/
  modMap : R_inf →ₐ[O] T_inf
  /-- Surjectivity of `modMap`. -/
  modMap_surjective : Function.Surjective modMap
  /-- Scalar compatibility of `A_inf` and `R_inf` on `M_inf` via `pres`. -/
  pres_smul : ∀ (a : A_inf) (m : M_inf), a • m = pres a • m
  /-- Scalar compatibility of `R_inf` and `T_inf` on `M_inf` via `modMap`. -/
  modMap_smul : ∀ (r : R_inf) (m : M_inf), r • m = modMap r • m

namespace PatchedDeformationHeckeTower

section TowerBasic

variable {O A_inf R_inf T_inf M_inf : Type*}
  [CommRing O] [CommRing A_inf] [CommRing R_inf] [CommRing T_inf]
  [Algebra O A_inf] [Algebra O R_inf] [Algebra O T_inf]
  [AddCommGroup M_inf] [Module A_inf M_inf] [Module R_inf M_inf] [Module T_inf M_inf]
  [Module.Finite T_inf M_inf] [FaithfulSMul T_inf M_inf]

/-- Composite `O`-algebra presentation `A_inf →ₐ[O] T_inf` (`\label{def:dhi-patched-tower}`). -/
def compPres (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf) :
    A_inf →ₐ[O] T_inf :=
  tower.modMap.comp tower.pres

/-- Evaluation of `compPres` (`\label{def:dhi-patched-tower}`). -/
@[scoped simp]
lemma compPres_apply (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf)
    (a : A_inf) : tower.compPres a = tower.modMap (tower.pres a) :=
  rfl

/-- Surjectivity of `compPres` (`\label{lem:dhi-patched-tower-basic}`). -/
theorem compPres_surjective (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf) :
    Function.Surjective tower.compPres :=
  tower.modMap_surjective.comp tower.pres_surjective

/-- Scalar compatibility of `A_inf` and `T_inf` via `compPres`
(`\label{lem:dhi-patched-tower-basic}`). -/
theorem compPres_smul (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf)
    (a : A_inf) (m : M_inf) : a • m = tower.compPres a • m := by
  rw [tower.pres_smul, tower.modMap_smul, compPres_apply]

/-- Automatic finite generation of `M_inf` over `R_inf` (`\label{lem:dhi-patched-tower-basic}`). -/
theorem finite_R_inf (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf) :
    Module.Finite R_inf M_inf :=
  module_finite_of_surjective_smul tower.modMap.toRingHom tower.modMap_surjective tower.modMap_smul

/-- Automatic finite generation of `M_inf` over `A_inf` (`\label{lem:dhi-patched-tower-basic}`). -/
theorem finite_A_inf (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf) :
    Module.Finite A_inf M_inf :=
  module_finite_of_surjective_smul tower.compPres.toRingHom tower.compPres_surjective
    tower.compPres_smul

/-- Identification `Ann_{R_inf}(M_inf) = ker(modMap)` (`\label{lem:dhi-patched-tower-basic}`). -/
theorem annihilator_R_eq_ker_modMap
    (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf) :
    Module.annihilator R_inf M_inf = RingHom.ker tower.modMap.toRingHom := by
  ext r
  rw [Module.mem_annihilator, RingHom.mem_ker]
  refine ⟨fun hr => eq_of_smul_eq_smul (α := M_inf) fun m => ?_, fun hr m => ?_⟩
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← tower.modMap_smul, hr m, zero_smul]
  · have hm0 : tower.modMap r = 0 := hr
    rw [tower.modMap_smul, hm0, zero_smul]

/-- Identification `Ann_{A_inf}(M_inf) = ker(compPres)` (`\label{lem:dhi-patched-tower-basic}`). -/
theorem annihilator_A_eq_ker_compPres
    (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf) :
    Module.annihilator A_inf M_inf = RingHom.ker tower.compPres.toRingHom := by
  ext a
  rw [Module.mem_annihilator, RingHom.mem_ker]
  refine ⟨fun ha => eq_of_smul_eq_smul (α := M_inf) fun m => ?_, fun ha m => ?_⟩
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← tower.compPres_smul, ha m, zero_smul]
  · have hc0 : tower.compPres a = 0 := ha
    rw [tower.compPres_smul, hc0, zero_smul]

/-- Equality `Module.supportDim R_inf M_inf = Module.supportDim T_inf M_inf`
(`\label{lem:dhi-patched-tower-basic}`). -/
theorem supportDim_R_eq_T (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf) :
    Module.supportDim R_inf M_inf = Module.supportDim T_inf M_inf :=
  supportDim_eq_of_surjective_smul tower.modMap.toRingHom tower.modMap_surjective tower.modMap_smul

/-- Equality `Module.supportDim A_inf M_inf = Module.supportDim T_inf M_inf`
(`\label{lem:dhi-patched-tower-basic}`). -/
theorem supportDim_A_eq_T (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf) :
    Module.supportDim A_inf M_inf = Module.supportDim T_inf M_inf :=
  supportDim_eq_of_surjective_smul tower.compPres.toRingHom tower.compPres_surjective
    tower.compPres_smul

end TowerBasic

end PatchedDeformationHeckeTower
open scoped PatchedDeformationHeckeTower

section PatchedIso

variable {O A_inf R_inf T_inf M_inf : Type*}
  [CommRing O] [CommRing A_inf] [CommRing R_inf] [CommRing T_inf]
  [Algebra O A_inf] [Algebra O R_inf] [Algebra O T_inf]
  [AddCommGroup M_inf] [Module A_inf M_inf] [Module R_inf M_inf] [Module T_inf M_inf]
  [Module.Finite T_inf M_inf] [FaithfulSMul T_inf M_inf]

/-- **Patched Presentation and Hecke Bijectivity** (`\label{thm:dhi-patched-bijective}`,
Taylor--Wiles 1995, §3; Diamond 1997, Theorem 2.4): under `ringKrullDim A_inf = d ≤
Module.supportDim A_inf M_inf`, both kernels and annihilators vanish and `pres`, `modMap` are
bijective. -/
theorem patched_presentation_and_hecke_bijective [IsDomain A_inf]
    (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf)
    {d : ℕ} (hd : ringKrullDim A_inf = (d : WithBot ℕ∞))
    (hdim : (d : WithBot ℕ∞) ≤ Module.supportDim A_inf M_inf) :
    Module.annihilator A_inf M_inf = ⊥ ∧
      RingHom.ker tower.pres.toRingHom = ⊥ ∧
      RingHom.ker tower.modMap.toRingHom = ⊥ ∧
      Function.Bijective tower.pres ∧
      Function.Bijective tower.modMap ∧
      Module.annihilator R_inf M_inf = ⊥ := by
  have _ : Module.Finite A_inf M_inf := tower.finite_A_inf
  have hannA := annihilator_eq_bot_of_krullDim_le_supportDim hd (hd ▸ hdim)
  have hker_comp : RingHom.ker tower.compPres.toRingHom = ⊥ :=
    tower.annihilator_A_eq_ker_compPres ▸ hannA
  have hker_pres : RingHom.ker tower.pres.toRingHom = ⊥ := by
    refine eq_bot_iff.mpr fun a ha => ?_
    have hpa : tower.pres a = 0 := ha
    have hca : a ∈ RingHom.ker tower.compPres.toRingHom := by
      change tower.modMap (tower.pres a) = 0
      rw [hpa, map_zero]
    rwa [hker_comp] at hca
  have hker_mod : RingHom.ker tower.modMap.toRingHom = ⊥ := by
    refine eq_bot_iff.mpr fun r hr => ?_
    obtain ⟨a, rfl⟩ := tower.pres_surjective r
    have hca : a ∈ RingHom.ker tower.compPres.toRingHom := hr
    have ha0 : a = 0 := by rwa [hker_comp, Submodule.mem_bot] at hca
    rw [Submodule.mem_bot, ha0, map_zero]
  have hinj_pres := (RingHom.injective_iff_ker_eq_bot tower.pres.toRingHom).mpr hker_pres
  have hinj_mod := (RingHom.injective_iff_ker_eq_bot tower.modMap.toRingHom).mpr hker_mod
  have hannR : Module.annihilator R_inf M_inf = ⊥ := by
    rw [tower.annihilator_R_eq_ker_modMap, hker_mod]
  exact ⟨hannA, hker_pres, hker_mod, ⟨hinj_pres, tower.pres_surjective⟩,
    ⟨hinj_mod, tower.modMap_surjective⟩, hannR⟩

/-- Canonical `O`-algebra isomorphism `A_inf ≃ₐ[O] R_inf` (`\label{cor:dhi-patched-alg-equiv}`). -/
noncomputable def presEquiv [IsDomain A_inf]
    (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf)
    {d : ℕ} (hd : ringKrullDim A_inf = (d : WithBot ℕ∞))
    (hdim : (d : WithBot ℕ∞) ≤ Module.supportDim A_inf M_inf) : A_inf ≃ₐ[O] R_inf :=
  AlgEquiv.ofBijective tower.pres
    (patched_presentation_and_hecke_bijective tower hd hdim).2.2.2.1

/-- Evaluation of `presEquiv` (`\label{cor:dhi-patched-alg-equiv}`). -/
@[scoped simp]
lemma presEquiv_apply [IsDomain A_inf]
    (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf)
    {d : ℕ} (hd : ringKrullDim A_inf = (d : WithBot ℕ∞))
    (hdim : (d : WithBot ℕ∞) ≤ Module.supportDim A_inf M_inf) (a : A_inf) :
    presEquiv tower hd hdim a = tower.pres a :=
  rfl

/-- Canonical `O`-algebra isomorphism `R_inf ≃ₐ[O] T_inf` (`\label{cor:dhi-patched-alg-equiv}`). -/
noncomputable def heckeEquiv [IsDomain A_inf]
    (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf)
    {d : ℕ} (hd : ringKrullDim A_inf = (d : WithBot ℕ∞))
    (hdim : (d : WithBot ℕ∞) ≤ Module.supportDim A_inf M_inf) : R_inf ≃ₐ[O] T_inf :=
  AlgEquiv.ofBijective tower.modMap
    (patched_presentation_and_hecke_bijective tower hd hdim).2.2.2.2.1

/-- Evaluation of `heckeEquiv` (`\label{cor:dhi-patched-alg-equiv}`). -/
@[scoped simp]
lemma heckeEquiv_apply [IsDomain A_inf]
    (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf)
    {d : ℕ} (hd : ringKrullDim A_inf = (d : WithBot ℕ∞))
    (hdim : (d : WithBot ℕ∞) ≤ Module.supportDim A_inf M_inf) (r : R_inf) :
    heckeEquiv tower hd hdim r = tower.modMap r :=
  rfl

/-- Canonical patched modularity `O`-algebra isomorphism `R_inf ≃ₐ[O] T_inf`
(`\label{cor:dhi-patched-alg-equiv}`). -/
noncomputable def patchedDeformationHeckeAlgEquiv [IsDomain A_inf]
    (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf)
    {d : ℕ} (hd : ringKrullDim A_inf = (d : WithBot ℕ∞))
    (hdim : (d : WithBot ℕ∞) ≤ Module.supportDim A_inf M_inf) : R_inf ≃ₐ[O] T_inf :=
  heckeEquiv tower hd hdim

/-- Evaluation of `patchedDeformationHeckeAlgEquiv` (`\label{cor:dhi-patched-alg-equiv}`). -/
@[scoped simp]
lemma patchedDeformationHeckeAlgEquiv_apply [IsDomain A_inf]
    (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf)
    {d : ℕ} (hd : ringKrullDim A_inf = (d : WithBot ℕ∞))
    (hdim : (d : WithBot ℕ∞) ≤ Module.supportDim A_inf M_inf) (r : R_inf) :
    patchedDeformationHeckeAlgEquiv tower hd hdim r = tower.modMap r := rfl

/-- Integral-domain property of `R_inf` (`\label{cor:dhi-patched-alg-equiv}`). -/
theorem patched_isDomain_R_inf [IsDomain A_inf]
    (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf)
    {d : ℕ} (hd : ringKrullDim A_inf = (d : WithBot ℕ∞))
    (hdim : (d : WithBot ℕ∞) ≤ Module.supportDim A_inf M_inf) : IsDomain R_inf :=
  Function.Injective.isDomain (presEquiv tower hd hdim).symm.toRingHom
    (presEquiv tower hd hdim).symm.injective

/-- Integral-domain property of `T_inf` (`\label{cor:dhi-patched-alg-equiv}`). -/
theorem patched_isDomain_T_inf [IsDomain A_inf]
    (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf)
    {d : ℕ} (hd : ringKrullDim A_inf = (d : WithBot ℕ∞))
    (hdim : (d : WithBot ℕ∞) ≤ Module.supportDim A_inf M_inf) : IsDomain T_inf :=
  let tot : A_inf ≃ₐ[O] T_inf := (presEquiv tower hd hdim).trans (heckeEquiv tower hd hdim)
  Function.Injective.isDomain tot.symm.toRingHom tot.symm.injective

/-- Patched `O`-algebra isomorphism `R_inf ≃ₐ[O] T_inf` from an `M_inf`-regular sequence in
`Ring.jacobson S_inf` of length `ringKrullDim A_inf` (`\label{cor:dhi-patched-alg-equiv}`). -/
noncomputable def patchedAlgEquivOfRegularSequence
    {S_inf : Type*} [CommRing S_inf] [IsNoetherianRing S_inf]
    [Algebra S_inf T_inf] [Module.Finite S_inf T_inf]
    [Module S_inf M_inf] [IsScalarTower S_inf T_inf M_inf] [IsDomain A_inf]
    (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf)
    (rs : List S_inf) (hreg : RingTheory.Sequence.IsRegular M_inf rs)
    (hjac : ∀ x ∈ rs, x ∈ Ring.jacobson S_inf)
    (hd : ringKrullDim A_inf = (rs.length : WithBot ℕ∞)) : R_inf ≃ₐ[O] T_inf :=
  patchedDeformationHeckeAlgEquiv tower hd (by
    rw [tower.supportDim_A_eq_T]
    exact le_supportDim_of_isRegular_jacobson_finite_algebra (S := S_inf) (A := T_inf) rs hreg hjac)

end PatchedIso

/-! ### 3. Augmentation Specialization Descent to Base Level -/

/-- Compatibility of coinvariant submodules under pushing forward `𝔞_S : Ideal S_inf` along
`S_inf → R_inf` (`\label{def:dhi-base-specialization}`). -/
theorem coinvariant_smul_restrictScalars_eq {S_inf R_inf M_inf : Type*}
    [CommRing S_inf] [CommRing R_inf] [Algebra S_inf R_inf]
    [AddCommGroup M_inf] [Module S_inf M_inf] [Module R_inf M_inf]
    [IsScalarTower S_inf R_inf M_inf] (𝔞_S : Ideal S_inf) :
    ((Ideal.map (algebraMap S_inf R_inf) 𝔞_S) • (⊤ : Submodule R_inf M_inf)).restrictScalars
        S_inf = 𝔞_S • (⊤ : Submodule S_inf M_inf) := by
  apply le_antisymm
  · intro x hx
    change x ∈ (Ideal.map (algebraMap S_inf R_inf) 𝔞_S) • (⊤ : Submodule R_inf M_inf) at hx
    refine Submodule.smul_induction_on hx ?_ (fun _ _ hu hv => Submodule.add_mem _ hu hv)
    intro r hr m _
    have hall : ∀ n : M_inf, r • n ∈ 𝔞_S • (⊤ : Submodule S_inf M_inf) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
      · rintro _ ⟨s, hs, rfl⟩ n
        exact IsScalarTower.algebraMap_smul R_inf s n ▸ Submodule.smul_mem_smul hs Submodule.mem_top
      · exact fun n => (zero_smul R_inf n).symm ▸ Submodule.zero_mem _
      · exact fun a b _ _ ha hb n => (add_smul a b n).symm ▸ Submodule.add_mem _ (ha n) (hb n)
      · intro c a _ ha n
        rw [smul_eq_mul, mul_comm, mul_smul]
        exact ha (c • n)
    exact hall m
  · refine Submodule.smul_le.mpr fun s hs m _ => ?_
    change s • m ∈ (Ideal.map (algebraMap S_inf R_inf) 𝔞_S) • (⊤ : Submodule R_inf M_inf)
    rw [← IsScalarTower.algebraMap_smul R_inf s m]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem (algebraMap S_inf R_inf) hs)
      Submodule.mem_top

/-- A **base-level augmentation specialization tower** (`\label{def:dhi-base-specialization}`,
Taylor--Wiles 1995, Theorem 1; Diamond 1997, Theorem 2.4) packages `(R_inf ⧸ augIdeal) ≃ₐ[O] R_S`,
surjective `baseModMap : R_S →ₐ[O] T_S`, and semilinear `(M_inf ⧸ augIdeal • ⊤) ≃+ M_S`. -/
structure BaseSpecializationTower (O R_inf R_S T_S M_inf M_S : Type*)
    [CommRing O] [CommRing R_inf] [CommRing R_S] [CommRing T_S]
    [Algebra O R_inf] [Algebra O R_S] [Algebra O T_S]
    [AddCommGroup M_inf] [Module R_inf M_inf]
    [AddCommGroup M_S] [Module R_S M_S] [Module T_S M_S] [FaithfulSMul T_S M_S] where
  /-- Augmentation ideal `J ≤ R_inf` (such as `𝔞_S R_inf`). -/
  augIdeal : Ideal R_inf
  /-- Specialization `O`-algebra isomorphism `(R_inf ⧸ augIdeal) ≃ₐ[O] R_S`. -/
  quotEquiv : (R_inf ⧸ augIdeal) ≃ₐ[O] R_S
  /-- Surjective base-level modularity `O`-algebra map `R_S →ₐ[O] T_S`. -/
  baseModMap : R_S →ₐ[O] T_S
  /-- Surjectivity of `baseModMap`. -/
  baseModMap_surjective : Function.Surjective baseModMap
  /-- Scalar compatibility of `R_S` and `T_S` on `M_S` via `baseModMap`. -/
  baseModMap_smul : ∀ (r : R_S) (m : M_S), r • m = baseModMap r • m
  /-- Coinvariant specialization additive isomorphism `(M_inf ⧸ augIdeal • ⊤) ≃+ M_S`. -/
  coinvEquiv : (M_inf ⧸ augIdeal • (⊤ : Submodule R_inf M_inf)) ≃+ M_S
  /-- Semilinearity of `coinvEquiv` with respect to `quotEquiv`. -/
  coinvEquiv_smul :
    ∀ (q : R_inf ⧸ augIdeal) (x : M_inf ⧸ augIdeal • (⊤ : Submodule R_inf M_inf)),
      coinvEquiv (q • x) = quotEquiv q • coinvEquiv x

namespace BaseSpecializationTower

section QuotToBase

variable {O R_inf R_S T_S M_inf M_S : Type*}
  [CommRing O] [CommRing R_inf] [CommRing R_S] [CommRing T_S]
  [Algebra O R_inf] [Algebra O R_S] [Algebra O T_S]
  [AddCommGroup M_inf] [Module R_inf M_inf]
  [AddCommGroup M_S] [Module R_S M_S] [Module T_S M_S] [FaithfulSMul T_S M_S]

/-- Canonical specialization `O`-algebra map `R_inf →ₐ[O] R_S`
(`\label{def:dhi-base-specialization}`). -/
def quotToBase (spec : BaseSpecializationTower O R_inf R_S T_S M_inf M_S) : R_inf →ₐ[O] R_S :=
  spec.quotEquiv.toAlgHom.comp (Ideal.Quotient.mkₐ O spec.augIdeal)

/-- Evaluation of `quotToBase` (`\label{def:dhi-base-specialization}`). -/
@[scoped simp]
lemma quotToBase_apply (spec : BaseSpecializationTower O R_inf R_S T_S M_inf M_S) (r : R_inf) :
    spec.quotToBase r = spec.quotEquiv (Ideal.Quotient.mk spec.augIdeal r) :=
  rfl

end QuotToBase

end BaseSpecializationTower
open scoped BaseSpecializationTower

/-- Cyclic `BaseSpecializationTower` canonically induced by `π : R_inf →ₐ[O] O` with kernel
`Ideal.span {t}` (`\label{def:dhi-base-specialization}`). -/
noncomputable def retractionCyclicSpecialization {O R_inf : Type*} [CommRing O] [CommRing R_inf]
    [Algebra O R_inf] (π : R_inf →ₐ[O] O) (t : R_inf)
    (hker : RingHom.ker π.toRingHom = Ideal.span {t}) :
    BaseSpecializationTower O R_inf O O R_inf O :=
  let hsurj : Function.Surjective π := fun c => ⟨algebraMap O R_inf c, π.commutes c⟩
  let qEquiv : (R_inf ⧸ Ideal.span {t}) ≃ₐ[O] O :=
    (Ideal.quotientEquivAlgOfEq O hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  let heq : Ideal.span {t} • (⊤ : Submodule R_inf R_inf) = Ideal.span {t} := by simp
  { augIdeal := Ideal.span {t}
    quotEquiv := qEquiv
    baseModMap := AlgHom.id O O
    baseModMap_surjective := Function.surjective_id
    baseModMap_smul := fun _ _ => rfl
    coinvEquiv := (Submodule.quotEquivOfEq _ _ heq).toAddEquiv.trans qEquiv.toRingEquiv.toAddEquiv
    coinvEquiv_smul := fun q x => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact map_mul π r m }

/-- Rank-two multiplicity-two `BaseSpecializationTower` induced on `M_inf = R_inf × R_inf` and
`M_S = O × O` by `π : R_inf →ₐ[O] O` with kernel `Ideal.span {t}`
(`\label{def:dhi-base-specialization}`). -/
noncomputable def retractionRankTwoSpecialization {O R_inf : Type*} [CommRing O] [CommRing R_inf]
    [Algebra O R_inf] (π : R_inf →ₐ[O] O) (t : R_inf)
    (hker : RingHom.ker π.toRingHom = Ideal.span {t}) :
    BaseSpecializationTower O R_inf O O (R_inf × R_inf) (O × O) :=
  let hsurj : Function.Surjective π := fun c => ⟨algebraMap O R_inf c, π.commutes c⟩
  let qEquiv : (R_inf ⧸ Ideal.span {t}) ≃ₐ[O] O :=
    (Ideal.quotientEquivAlgOfEq O hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  let π₂ : (R_inf × R_inf) →+ (O × O) :=
    { toFun := fun p => (π p.1, π p.2)
      map_zero' := Prod.ext (map_zero π) (map_zero π)
      map_add' := fun p₁ p₂ => Prod.ext (map_add π p₁.1 p₂.1) (map_add π p₁.2 p₂.2) }
  let hsurj₂ : Function.Surjective π₂ := fun c =>
    ⟨(algebraMap O R_inf c.1, algebraMap O R_inf c.2),
      Prod.ext (π.commutes c.1) (π.commutes c.2)⟩
  let hker₂ : AddMonoidHom.ker π₂ =
      (Ideal.span {t} • (⊤ : Submodule R_inf (R_inf × R_inf))).toAddSubgroup := by
    ext p
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup]
    refine ⟨fun hp => ?_, fun hmem => Submodule.smul_induction_on hmem ?_
      (fun _ _ hu hv => by rw [map_add, hu, hv, add_zero])⟩
    · have hp1 : p.1 ∈ Ideal.span {t} := by
        rw [← hker, RingHom.mem_ker]
        exact congr_arg Prod.fst hp
      have hp2 : p.2 ∈ Ideal.span {t} := by
        rw [← hker, RingHom.mem_ker]
        exact congr_arg Prod.snd hp
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hp1
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hp2
      rw [show p = t • (a, b) from Prod.ext ha hb]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
    · intro r hr m _
      have hr0 : π r = 0 := by
        change r ∈ RingHom.ker π.toRingHom
        rwa [hker]
      have h1 : π (r * m.1) = 0 := by rw [map_mul, hr0, zero_mul]
      have h2 : π (r * m.2) = 0 := by rw [map_mul, hr0, zero_mul]
      exact Prod.ext h1 h2
  { augIdeal := Ideal.span {t}
    quotEquiv := qEquiv
    baseModMap := AlgHom.id O O
    baseModMap_surjective := Function.surjective_id
    baseModMap_smul := fun _ _ => rfl
    coinvEquiv := (QuotientAddGroup.quotientAddEquivOfEq hker₂.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective π₂ hsurj₂)
    coinvEquiv_smul := fun q x => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact Prod.ext (map_mul π r m.1) (map_mul π r m.2) }

/-! #### Regime 1: Free-over-$R_\infty$ specialization (Taylor--Wiles 1995, Theorem 1) -/

private noncomputable def basisOfRingEquivAddEquiv {ι A B N₁ N₂ : Type*}
    [CommRing A] [CommRing B] [AddCommGroup N₁] [Module A N₁] [AddCommGroup N₂] [Module B N₂]
    (e : A ≃+* B) (φ : N₁ ≃+ N₂) (hsmul : ∀ (a : A) (x : N₁), φ (a • x) = e a • φ x)
    (b : Module.Basis ι A N₁) : Module.Basis ι B N₂ := by
  have hsmul_symm : ∀ (r : B) (y : N₂), φ.symm (r • y) = e.symm r • φ.symm y := fun r y => by
    apply φ.injective
    rw [φ.apply_symm_apply, hsmul, e.apply_symm_apply, φ.apply_symm_apply]
  refine Module.Basis.ofRepr
    { toFun := fun y => Finsupp.mapRange e e.map_zero (b.repr (φ.symm y))
      invFun := fun f => φ (b.repr.symm (Finsupp.mapRange e.symm e.symm.map_zero f))
      left_inv := fun y => by
        dsimp only
        have hfg :
            Finsupp.mapRange e.symm e.symm.map_zero
              (Finsupp.mapRange e e.map_zero (b.repr (φ.symm y))) = b.repr (φ.symm y) := by
          ext i
          simp
        rw [hfg, b.repr.symm_apply_apply, φ.apply_symm_apply]
      right_inv := fun f => by
        dsimp only
        rw [φ.symm_apply_apply, b.repr.apply_symm_apply]
        exact Finsupp.ext fun _ => by simp
      map_add' := fun _ _ => Finsupp.ext fun _ => by simp
      map_smul' := fun _ _ => Finsupp.ext fun _ => by simp [hsmul_symm] }

private lemma free_of_ringEquiv_addEquiv {A B N₁ N₂ : Type*}
    [CommRing A] [CommRing B] [AddCommGroup N₁] [Module A N₁] [Module.Free A N₁]
    [AddCommGroup N₂] [Module B N₂] (e : A ≃+* B) (φ : N₁ ≃+ N₂)
    (hsmul : ∀ (a : A) (x : N₁), φ (a • x) = e a • φ x) : Module.Free B N₂ :=
  Module.Free.of_basis (basisOfRingEquivAddEquiv e φ hsmul (Module.Free.chooseBasis A N₁))

/-- Every nontrivial free module over a commutative ring is faithful
(`\label{thm:dhi-base-free-regime}`). -/
theorem faithfulSMul_of_free_of_nontrivial {B N : Type*} [CommRing B]
    [AddCommGroup N] [Module B N] [Module.Free B N] [Nontrivial N] : FaithfulSMul B N := by
  let ι := Module.Free.ChooseBasisIndex B N
  let b : Module.Basis ι B N := Module.Free.chooseBasis B N
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    obtain ⟨x, y, hxy⟩ := exists_pair_ne N
    exact hxy (b.repr.injective (Finsupp.ext fun i => IsEmpty.elim hempty i))
  obtain ⟨i₀⟩ := hne
  refine ⟨fun {r₁ r₂} hr => ?_⟩
  have hzero : (r₁ - r₂) • b i₀ = 0 := by rw [sub_smul, hr (b i₀), sub_self]
  have hcoeff := congr_arg (fun v => (b.repr v) i₀) hzero
  simp only [map_smul, map_zero, Finsupp.coe_smul, Finsupp.coe_zero, Pi.smul_apply,
    Pi.zero_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoeff
  exact sub_eq_zero.mp hcoeff

section FreeRegime

variable {O R_inf R_S T_S M_inf M_S : Type*}
  [CommRing O] [CommRing R_inf] [CommRing R_S] [CommRing T_S]
  [Algebra O R_inf] [Algebra O R_S] [Algebra O T_S]
  [AddCommGroup M_inf] [Module R_inf M_inf]
  [AddCommGroup M_S] [Module R_S M_S] [Module T_S M_S] [FaithfulSMul T_S M_S]

/-- **Base-Level Freeness, Faithfulness, and Kernel Vanishing**
(`\label{thm:dhi-base-free-regime}`, Taylor--Wiles 1995, Theorem 1): when `M_inf` is nontrivial
and free over `R_inf` and `R_inf ⧸ spec.augIdeal` is nontrivial, `M_S` is nontrivial, free, and
faithful over `R_S`, forcing `ker(baseModMap) = ⊥` and bijectivity of `baseModMap`. -/
theorem base_level_free_and_ker_eq_bot
    (spec : BaseSpecializationTower O R_inf R_S T_S M_inf M_S)
    [Module.Free R_inf M_inf] [Nontrivial M_inf] [Nontrivial (R_inf ⧸ spec.augIdeal)] :
    Nontrivial M_S ∧ Module.Free R_S M_S ∧ FaithfulSMul R_S M_S ∧
      RingHom.ker spec.baseModMap.toRingHom = ⊥ ∧ Function.Bijective spec.baseModMap := by
  let ι := Module.Free.ChooseBasisIndex R_inf M_inf
  let b₀ : Module.Basis ι R_inf M_inf := Module.Free.chooseBasis R_inf M_inf
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M_inf
    exact hxy (b₀.repr.injective (Finsupp.ext fun i => IsEmpty.elim hempty i))
  let e_quot : ((R_inf ⧸ spec.augIdeal) ⊗[R_inf] M_inf) ≃ₗ[R_inf ⧸ spec.augIdeal]
      (M_inf ⧸ spec.augIdeal • (⊤ : Submodule R_inf M_inf)) :=
    (TensorProduct.quotTensorEquivQuotSMul M_inf spec.augIdeal).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective
  let b_quot := (Algebra.TensorProduct.basis (R_inf ⧸ spec.augIdeal) b₀).map e_quot
  let b_base : Module.Basis ι R_S M_S :=
    basisOfRingEquivAddEquiv spec.quotEquiv.toRingEquiv spec.coinvEquiv
      spec.coinvEquiv_smul b_quot
  have hfree : Module.Free R_S M_S := Module.Free.of_basis b_base
  have _ : Nontrivial R_S := Function.Injective.nontrivial spec.quotEquiv.injective
  obtain ⟨i₀⟩ := hne
  have hnt_MS : Nontrivial M_S := ⟨⟨b_base i₀, 0, fun h0 => by
    have hc := congr_arg (fun v => (b_base.repr v) i₀) h0
    simp only [Module.Basis.repr_self, Finsupp.single_eq_same, map_zero,
      Finsupp.coe_zero, Pi.zero_apply] at hc
    exact one_ne_zero hc⟩⟩
  have hfaith : FaithfulSMul R_S M_S := faithfulSMul_of_free_of_nontrivial
  have hker : RingHom.ker spec.baseModMap.toRingHom = ⊥ := by
    refine eq_bot_iff.mpr fun r hr => ?_
    have hr0 : spec.baseModMap r = 0 := hr
    rw [Submodule.mem_bot]
    refine eq_of_smul_eq_smul (M := R_S) (α := M_S) fun m => ?_
    rw [spec.baseModMap_smul, hr0, zero_smul, zero_smul]
  have hinj := (RingHom.injective_iff_ker_eq_bot spec.baseModMap.toRingHom).mpr hker
  exact ⟨hnt_MS, hfree, hfaith, hker, ⟨hinj, spec.baseModMap_surjective⟩⟩

/-- Canonical base-level `O`-algebra isomorphism `R_S ≃ₐ[O] T_S` in the free regime
(`\label{thm:dhi-base-free-regime}`, Taylor--Wiles 1995, Theorem 1). -/
noncomputable def baseLevelFreeAlgEquiv
    (spec : BaseSpecializationTower O R_inf R_S T_S M_inf M_S)
    [Module.Free R_inf M_inf] [Nontrivial M_inf] [Nontrivial (R_inf ⧸ spec.augIdeal)] :
    R_S ≃ₐ[O] T_S :=
  AlgEquiv.ofBijective spec.baseModMap (base_level_free_and_ker_eq_bot spec).2.2.2.2

/-- Evaluation of `baseLevelFreeAlgEquiv` (`\label{thm:dhi-base-free-regime}`). -/
@[scoped simp]
lemma baseLevelFreeAlgEquiv_apply
    (spec : BaseSpecializationTower O R_inf R_S T_S M_inf M_S)
    [Module.Free R_inf M_inf] [Nontrivial M_inf] [Nontrivial (R_inf ⧸ spec.augIdeal)]
    (r : R_S) : baseLevelFreeAlgEquiv spec r = spec.baseModMap r := rfl

/-- Freeness of `M_S` over `T_S` in the free regime (`\label{thm:dhi-base-free-regime}`). -/
theorem base_level_free_T_S_of_free
    (spec : BaseSpecializationTower O R_inf R_S T_S M_inf M_S)
    [Module.Free R_inf M_inf] [Nontrivial M_inf] [Nontrivial (R_inf ⧸ spec.augIdeal)] :
    Module.Free T_S M_S :=
  let _ : Module.Free R_S M_S := (base_level_free_and_ker_eq_bot spec).2.1
  free_of_ringEquiv_addEquiv (baseLevelFreeAlgEquiv spec).toRingEquiv
    (AddEquiv.refl M_S) spec.baseModMap_smul

end FreeRegime

/-! #### Regime 2: General nilradical and reduced descent (Diamond 1997, Theorem 2.4) -/

/-- **Cayley--Hamilton Determinant Criterion for Quotient Annihilators**
(`\label{lem:dhi-cayley-hamilton-pow-mem}`, Matsumura 1986, Theorem 2.1; Diamond 1997,
Theorem 2.4): if `M_inf` is finitely generated over `R_inf` and `r • M_inf ⊆ J • M_inf`, then
`r ^ m ∈ J ⊔ Module.annihilator R_inf M_inf` for some `m : ℕ`. -/
theorem exists_pow_mem_sup_annihilator_of_smul_mem {R_inf M_inf : Type*}
    [CommRing R_inf] [AddCommGroup M_inf] [Module R_inf M_inf] [Module.Finite R_inf M_inf]
    (J : Ideal R_inf) {r : R_inf}
    (hr : ∀ m : M_inf, r • m ∈ J • (⊤ : Submodule R_inf M_inf)) :
    ∃ n : ℕ, r ^ n ∈ J ⊔ Module.annihilator R_inf M_inf := by
  let f : Module.End R_inf M_inf := algebraMap R_inf (Module.End R_inf M_inf) r
  have hrange : LinearMap.range f ≤ J • ⊤ := by
    rintro _ ⟨m, rfl⟩
    exact hr m
  obtain ⟨p, hmonic, -, hcoeff, haeval⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R_inf f J hrange
  refine ⟨p.natDegree, ?_⟩
  have heval_ann : Polynomial.eval r p ∈ Module.annihilator R_inf M_inf := by
    refine Module.mem_annihilator.mpr fun m => ?_
    have hmap :
        Polynomial.aeval f p = algebraMap R_inf (Module.End R_inf M_inf) (Polynomial.eval r p) := by
      rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    have hzero : (algebraMap R_inf (Module.End R_inf M_inf) (Polynomial.eval r p)) m = 0 := by
      rw [← hmap, haeval, LinearMap.zero_apply]
    simpa [Module.algebraMap_end_apply] using hzero
  have hsum :
      Polynomial.eval r p =
        (∑ k ∈ Finset.range p.natDegree, p.coeff k * r ^ k) + r ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hmonic.coeff_natDegree, one_mul]
  have hlow_mem : (∑ k ∈ Finset.range p.natDegree, p.coeff k * r ^ k) ∈ J :=
    Ideal.sum_mem J fun k hk =>
      J.mul_mem_right (r ^ k)
        (Ideal.pow_le_self (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)) (hcoeff k))
  have hdecomp :
      r ^ p.natDegree =
        -(∑ k ∈ Finset.range p.natDegree, p.coeff k * r ^ k) + Polynomial.eval r p := by
    rw [hsum]
    ring
  rw [hdecomp]
  exact Submodule.add_mem_sup (J.neg_mem hlow_mem) heval_ann

/-- Specialization of Cayley--Hamilton when `Module.annihilator R_inf M_inf = ⊥`
(`\label{lem:dhi-cayley-hamilton-pow-mem}`). -/
theorem exists_pow_mem_of_annihilator_eq_bot {R_inf M_inf : Type*}
    [CommRing R_inf] [AddCommGroup M_inf] [Module R_inf M_inf] [Module.Finite R_inf M_inf]
    (hann : Module.annihilator R_inf M_inf = ⊥) (J : Ideal R_inf) {r : R_inf}
    (hr : ∀ m : M_inf, r • m ∈ J • (⊤ : Submodule R_inf M_inf)) : ∃ n : ℕ, r ^ n ∈ J := by
  obtain ⟨n, hn⟩ := exists_pow_mem_sup_annihilator_of_smul_mem J hr
  rw [hann, sup_bot_eq] at hn
  exact ⟨n, hn⟩

/-- Inclusion `Ann_{R_inf ⧸ J}(M_inf ⧸ J • ⊤) ≤ nilradical (R_inf ⧸ J)` when
`Ann_{R_inf}(M_inf) = ⊥` (`\label{lem:dhi-cayley-hamilton-pow-mem}`). -/
theorem annihilator_quotient_le_nilradical {R_inf M_inf : Type*}
    [CommRing R_inf] [AddCommGroup M_inf] [Module R_inf M_inf] [Module.Finite R_inf M_inf]
    (hann : Module.annihilator R_inf M_inf = ⊥) (J : Ideal R_inf) :
    Module.annihilator (R_inf ⧸ J) (M_inf ⧸ J • (⊤ : Submodule R_inf M_inf)) ≤
      nilradical (R_inf ⧸ J) := by
  intro q hq
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Module.mem_annihilator] at hq
  have hr : ∀ m : M_inf, r • m ∈ J • (⊤ : Submodule R_inf M_inf) := fun m => by
    have hqm := hq (Submodule.Quotient.mk m)
    rwa [Module.Quotient.mk_smul_mk, Submodule.Quotient.mk_eq_zero] at hqm
  obtain ⟨n, hn⟩ := exists_pow_mem_of_annihilator_eq_bot hann J hr
  refine mem_nilradical.mpr ⟨n, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact hn

section NilradicalReducedRegime

variable {O R_inf R_S T_S M_inf M_S : Type*}
  [CommRing O] [CommRing R_inf] [CommRing R_S] [CommRing T_S]
  [Algebra O R_inf] [Algebra O R_S] [Algebra O T_S]
  [AddCommGroup M_inf] [Module R_inf M_inf]
  [AddCommGroup M_S] [Module R_S M_S] [Module T_S M_S] [FaithfulSMul T_S M_S]

/-- **Diamond's Base-Level Nilradical Kernel Bound** (`\label{thm:dhi-base-nilradical-reduced}`,
Diamond 1997, Theorem 2.4): `RingHom.ker spec.baseModMap.toRingHom ≤ nilradical R_S` whenever
`M_inf` is finitely generated over `R_inf` with `Module.annihilator R_inf M_inf = ⊥`. -/
theorem ker_baseModMap_le_nilradical
    (spec : BaseSpecializationTower O R_inf R_S T_S M_inf M_S)
    [Module.Finite R_inf M_inf] (hann : Module.annihilator R_inf M_inf = ⊥) :
    RingHom.ker spec.baseModMap.toRingHom ≤ nilradical R_S := by
  intro r hr
  have hr0 : spec.baseModMap r = 0 := hr
  let q : R_inf ⧸ spec.augIdeal := spec.quotEquiv.symm r
  have hq_ann :
      q ∈ Module.annihilator (R_inf ⧸ spec.augIdeal)
        (M_inf ⧸ spec.augIdeal • (⊤ : Submodule R_inf M_inf)) := by
    refine Module.mem_annihilator.mpr fun x => spec.coinvEquiv.injective ?_
    rw [map_zero, spec.coinvEquiv_smul, spec.quotEquiv.apply_symm_apply,
      spec.baseModMap_smul, hr0, zero_smul]
  obtain ⟨n, hn⟩ :=
    mem_nilradical.mp (annihilator_quotient_le_nilradical hann spec.augIdeal hq_ann)
  refine mem_nilradical.mpr ⟨n, ?_⟩
  have hqr : spec.quotEquiv q = r := spec.quotEquiv.apply_symm_apply r
  rw [← hqr, ← map_pow, hn, map_zero]

/-- Unconditional reduced-quotient `O`-algebra isomorphism
`(R_S ⧸ nilradical R_S) ≃ₐ[O] (T_S ⧸ nilradical T_S)`
(`\label{thm:dhi-base-nilradical-reduced}`). -/
noncomputable def baseLevelNilradicalQuotAlgEquiv
    (spec : BaseSpecializationTower O R_inf R_S T_S M_inf M_S)
    [Module.Finite R_inf M_inf] (hann : Module.annihilator R_inf M_inf = ⊥) :
    (R_S ⧸ nilradical R_S) ≃ₐ[O] (T_S ⧸ nilradical T_S) := by
  let ψ : R_S →ₐ[O] (T_S ⧸ nilradical T_S) :=
    (Ideal.Quotient.mkₐ O (nilradical T_S)).comp spec.baseModMap
  have hψ_surj : Function.Surjective ψ :=
    (Ideal.Quotient.mk_surjective).comp spec.baseModMap_surjective
  have hker_le := ker_baseModMap_le_nilradical spec hann
  have hψ_ker : RingHom.ker ψ.toRingHom = nilradical R_S := by
    ext r
    simp only [ψ, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
    refine ⟨?_, fun ⟨n, hn⟩ => ⟨n, by rw [← map_pow, hn, map_zero]⟩⟩
    rintro ⟨n, hn⟩
    rw [← map_pow] at hn
    obtain ⟨m, hm⟩ := mem_nilradical.mp (hker_le hn)
    exact ⟨n * m, by rwa [pow_mul]⟩
  exact (Ideal.quotientEquivAlgOfEq O hψ_ker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hψ_surj)

/-- **Diamond's Reduced-Hecke Base-Level Isomorphism** (`\label{thm:dhi-base-nilradical-reduced}`,
Diamond 1997, Theorem 2.4): when `T_S` is reduced, `(R_S ⧸ nilradical R_S) ≃ₐ[O] T_S`. -/
noncomputable def baseLevelModNilradicalAlgEquiv
    (spec : BaseSpecializationTower O R_inf R_S T_S M_inf M_S)
    [Module.Finite R_inf M_inf] [IsReduced T_S]
    (hann : Module.annihilator R_inf M_inf = ⊥) : (R_S ⧸ nilradical R_S) ≃ₐ[O] T_S := by
  have hker_eq : RingHom.ker spec.baseModMap.toRingHom = nilradical R_S := by
    refine le_antisymm (ker_baseModMap_le_nilradical spec hann) fun r hr => ?_
    obtain ⟨n, hn⟩ := mem_nilradical.mp hr
    have hpow : (spec.baseModMap r) ^ n = 0 := by rw [← map_pow, hn, map_zero]
    have hmem : spec.baseModMap r ∈ nilradical T_S := mem_nilradical.mpr ⟨n, hpow⟩
    rwa [nilradical_eq_bot_iff.mpr inferInstance, Submodule.mem_bot] at hmem
  exact (Ideal.quotientEquivAlgOfEq O hker_eq.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective spec.baseModMap_surjective)

/-- **Unconditional Reduced Base-Level Modularity Isomorphism**
(`\label{thm:dhi-base-nilradical-reduced}`, Diamond 1997, Theorem 2.4): when `R_S` is reduced and
`Ann_{R_inf}(M_inf) = ⊥`, `baseModMap` promotes to `R_S ≃ₐ[O] T_S`. -/
noncomputable def baseLevelAlgEquiv
    (spec : BaseSpecializationTower O R_inf R_S T_S M_inf M_S)
    [Module.Finite R_inf M_inf] [IsReduced R_S]
    (hann : Module.annihilator R_inf M_inf = ⊥) : R_S ≃ₐ[O] T_S := by
  have hker_bot : RingHom.ker spec.baseModMap.toRingHom = ⊥ := by
    apply le_bot_iff.mp
    rw [← nilradical_eq_bot_iff.mpr (inferInstance : IsReduced R_S)]
    exact ker_baseModMap_le_nilradical spec hann
  exact AlgEquiv.ofBijective spec.baseModMap
    ⟨(RingHom.injective_iff_ker_eq_bot spec.baseModMap.toRingHom).mpr hker_bot,
      spec.baseModMap_surjective⟩

/-- Evaluation of `baseLevelAlgEquiv` (`\label{thm:dhi-base-nilradical-reduced}`). -/
@[scoped simp]
lemma baseLevelAlgEquiv_apply
    (spec : BaseSpecializationTower O R_inf R_S T_S M_inf M_S)
    [Module.Finite R_inf M_inf] [IsReduced R_S]
    (hann : Module.annihilator R_inf M_inf = ⊥) (r : R_S) :
    baseLevelAlgEquiv spec hann r = spec.baseModMap r := rfl

/-- Variant of `baseLevelAlgEquiv` under `IsReduced (R_inf ⧸ spec.augIdeal)`
(`\label{thm:dhi-base-nilradical-reduced}`). -/
noncomputable def baseLevelAlgEquivOfReducedQuot
    (spec : BaseSpecializationTower O R_inf R_S T_S M_inf M_S)
    [Module.Finite R_inf M_inf] [IsReduced (R_inf ⧸ spec.augIdeal)]
    (hann : Module.annihilator R_inf M_inf = ⊥) : R_S ≃ₐ[O] T_S :=
  let _ : IsReduced R_S := ⟨fun x ⟨n, hxn⟩ => spec.quotEquiv.symm.injective (by
    rw [map_zero]
    exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hxn, map_zero]⟩)⟩
  baseLevelAlgEquiv spec hann

/-- **End-to-End Patched-to-Base Modularity Synthesis**
(`\label{thm:dhi-base-nilradical-reduced}`, Diamond 1997, Theorem 2.4): combining a patched tower
satisfying `d ≤ Module.supportDim A_inf M_inf` with a reduced base specialization tower yields
both `R_inf ≃ₐ[O] T_inf` and `R_S ≃ₐ[O] T_S` unconditionally. -/
noncomputable def diamondPatchedToBaseAlgEquiv {A_inf T_inf : Type*}
    [CommRing A_inf] [CommRing T_inf] [Algebra O A_inf] [Algebra O T_inf]
    [Module A_inf M_inf] [Module T_inf M_inf] [Module.Finite T_inf M_inf]
    [FaithfulSMul T_inf M_inf] [IsDomain A_inf] [IsReduced R_S]
    (tower : PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf)
    (spec : BaseSpecializationTower O R_inf R_S T_S M_inf M_S)
    {d : ℕ} (hd : ringKrullDim A_inf = (d : WithBot ℕ∞))
    (hdim : (d : WithBot ℕ∞) ≤ Module.supportDim A_inf M_inf) :
    (R_inf ≃ₐ[O] T_inf) × (R_S ≃ₐ[O] T_S) :=
  let _ : Module.Finite R_inf M_inf := tower.finite_R_inf
  let hannR := (patched_presentation_and_hecke_bijective tower hd hdim).2.2.2.2.2
  (patchedDeformationHeckeAlgEquiv tower hd hdim, baseLevelAlgEquiv spec hannR)

end NilradicalReducedRegime

/-! ### 4. Power-Series and Polynomial Witnesses and Excess-Generator Sharpness -/

section ConcreteWitnesses

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma powerSeries_X_mem_jacobson (k : Type*) [Field k] :
    (PowerSeries.X : PowerSeries k) ∈ Ring.jacobson (PowerSeries k) := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal (PowerSeries k), PowerSeries.maximalIdeal_eq_span_X]
  exact Ideal.subset_span rfl

private lemma isRegular_singleton_of_mem_jacobson {S M : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [Module.Finite S M] [Nontrivial M] {x : S}
    (hreg : IsSMulRegular M x) (hx : x ∈ Ring.jacobson S) :
    RingTheory.Sequence.IsRegular M [x] := by
  have hmem : x ∈ (Module.annihilator S M).jacobson :=
    (Module.annihilator S M).ringJacobson_le_jacobson hx
  have _ : Nontrivial (QuotSMulTop x M) :=
    Submodule.Quotient.nontrivial_iff.mpr
      (Submodule.top_ne_pointwise_smul_of_mem_jacobson_annihilator hmem).symm
  exact RingTheory.Sequence.IsRegular.cons hreg (RingTheory.Sequence.IsRegular.nil S _)

private lemma powerSeries_isRegular_self (k : Type*) [Field k] :
    RingTheory.Sequence.IsRegular (PowerSeries k) [(PowerSeries.X : PowerSeries k)] :=
  isRegular_singleton_of_mem_jacobson
    (fun _ _ hxy => mul_left_cancel₀ (PowerSeries.X_ne_zero (R := k)) hxy)
    (powerSeries_X_mem_jacobson k)

private lemma powerSeries_isRegular_prod (k : Type*) [Field k] :
    RingTheory.Sequence.IsRegular
      (PowerSeries k × PowerSeries k) [(PowerSeries.X : PowerSeries k)] := by
  have hX : (PowerSeries.X : PowerSeries k) ≠ 0 := PowerSeries.X_ne_zero (R := k)
  refine isRegular_singleton_of_mem_jacobson (fun _ _ hxy => Prod.ext
    (mul_left_cancel₀ hX (by simpa using congr_arg Prod.fst hxy))
    (mul_left_cancel₀ hX (by simpa using congr_arg Prod.snd hxy))) (powerSeries_X_mem_jacobson k)

/-- Concrete formal power-series cyclic `PatchedDeformationHeckeTower` over `ZMod 5`
(`\label{prop:dhi-powerseries-witnesses}`). -/
noncomputable def powerSeriesMod5CyclicTower :
    PatchedDeformationHeckeTower (ZMod 5)
      (PowerSeries (ZMod 5)) (PowerSeries (ZMod 5)) (PowerSeries (ZMod 5))
      (PowerSeries (ZMod 5)) :=
  ⟨AlgHom.id _ _, Function.surjective_id, AlgHom.id _ _, Function.surjective_id,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Concrete formal power-series cyclic `BaseSpecializationTower` over `ZMod 5` modulo `(X)`
(`\label{prop:dhi-powerseries-witnesses}`). -/
noncomputable def powerSeriesMod5CyclicSpecialization :
    BaseSpecializationTower (ZMod 5)
      (PowerSeries (ZMod 5)) (ZMod 5) (ZMod 5) (PowerSeries (ZMod 5)) (ZMod 5) :=
  retractionCyclicSpecialization
    { toRingHom := PowerSeries.constantCoeff, commutes' := PowerSeries.constantCoeff_C }
    PowerSeries.X
    (Ideal.ext fun _ => Iff.symm (Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff))

/-- Verification of all cyclic formal power-series properties over `(ZMod 5)⟦X⟧`
(`\label{prop:dhi-powerseries-witnesses}`). -/
theorem powerSeriesMod5_cyclic_witness :
    ringKrullDim (PowerSeries (ZMod 5)) = (1 : WithBot ℕ∞) ∧
      RingTheory.Sequence.IsRegular (PowerSeries (ZMod 5))
        [(PowerSeries.X : PowerSeries (ZMod 5))] ∧
      (1 : WithBot ℕ∞) ≤ Module.supportDim (PowerSeries (ZMod 5)) (PowerSeries (ZMod 5)) ∧
      Function.Bijective powerSeriesMod5CyclicTower.modMap ∧
      Function.Bijective powerSeriesMod5CyclicSpecialization.baseModMap := by
  have hd := IsDiscreteValuationRing.ringKrullDim_eq_one (PowerSeries (ZMod 5))
  have hreg := powerSeries_isRegular_self (ZMod 5)
  have hjac : ∀ x ∈ [(PowerSeries.X : PowerSeries (ZMod 5))],
      x ∈ Ring.jacobson (PowerSeries (ZMod 5)) := fun x hx =>
    (List.mem_singleton.mp hx) ▸ powerSeries_X_mem_jacobson (ZMod 5)
  have hdim := le_supportDim_of_isRegular_jacobson [(PowerSeries.X : PowerSeries (ZMod 5))]
    hreg hjac
  have _ : Nontrivial (PowerSeries (ZMod 5) ⧸ powerSeriesMod5CyclicSpecialization.augIdeal) :=
    Function.Injective.nontrivial powerSeriesMod5CyclicSpecialization.quotEquiv.symm.injective
  exact ⟨hd, hreg, hdim,
    (patched_presentation_and_hecke_bijective powerSeriesMod5CyclicTower hd hdim).2.2.2.2.1,
    (base_level_free_and_ker_eq_bot powerSeriesMod5CyclicSpecialization).2.2.2.2⟩

/-- Concrete formal power-series multiplicity-two `PatchedDeformationHeckeTower` over `ℚ`
(`\label{prop:dhi-powerseries-witnesses}`). -/
noncomputable def powerSeriesRatRankTwoTower :
    PatchedDeformationHeckeTower ℚ
      (PowerSeries ℚ) (PowerSeries ℚ) (PowerSeries ℚ) (PowerSeries ℚ × PowerSeries ℚ) :=
  ⟨AlgHom.id _ _, Function.surjective_id, AlgHom.id _ _, Function.surjective_id,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Concrete formal power-series multiplicity-two `BaseSpecializationTower` over `ℚ`
(`\label{prop:dhi-powerseries-witnesses}`). -/
noncomputable def powerSeriesRatRankTwoSpecialization :
    BaseSpecializationTower ℚ
      (PowerSeries ℚ) ℚ ℚ (PowerSeries ℚ × PowerSeries ℚ) (ℚ × ℚ) :=
  retractionRankTwoSpecialization
    { toRingHom := PowerSeries.constantCoeff, commutes' := PowerSeries.constantCoeff_C }
    PowerSeries.X
    (Ideal.ext fun _ => Iff.symm (Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff))

/-- Verification of multiplicity-two formal power-series patching and base descent over `ℚ⟦X⟧`
(`\label{prop:dhi-powerseries-witnesses}`). -/
theorem powerSeriesRat_rankTwo_witness :
    ringKrullDim (PowerSeries ℚ) = (1 : WithBot ℕ∞) ∧
      RingTheory.Sequence.IsRegular (PowerSeries ℚ × PowerSeries ℚ)
        [(PowerSeries.X : PowerSeries ℚ)] ∧
      (1 : WithBot ℕ∞) ≤ Module.supportDim (PowerSeries ℚ) (PowerSeries ℚ × PowerSeries ℚ) ∧
      Nonempty ((PowerSeries ℚ ≃ₐ[ℚ] PowerSeries ℚ) × (ℚ ≃ₐ[ℚ] ℚ)) := by
  have hd := IsDiscreteValuationRing.ringKrullDim_eq_one (PowerSeries ℚ)
  have hreg := powerSeries_isRegular_prod ℚ
  have hjac : ∀ x ∈ [(PowerSeries.X : PowerSeries ℚ)], x ∈ Ring.jacobson (PowerSeries ℚ) :=
    fun x hx => (List.mem_singleton.mp hx) ▸ powerSeries_X_mem_jacobson ℚ
  have hdim := le_supportDim_of_isRegular_jacobson [(PowerSeries.X : PowerSeries ℚ)] hreg hjac
  exact ⟨hd, hreg, hdim,
    ⟨diamondPatchedToBaseAlgEquiv powerSeriesRatRankTwoTower
      powerSeriesRatRankTwoSpecialization hd hdim⟩⟩

/-! #### Polynomial cyclic and multiplicity-two witnesses -/

/-- Concrete polynomial cyclic `PatchedDeformationHeckeTower` over `ZMod 5`
(`\label{prop:dhi-polynomial-witnesses}`). -/
noncomputable def polyMod5CyclicTower :
    PatchedDeformationHeckeTower (ZMod 5)
      (Polynomial (ZMod 5)) (Polynomial (ZMod 5)) (Polynomial (ZMod 5))
      (Polynomial (ZMod 5)) :=
  ⟨AlgHom.id _ _, Function.surjective_id, AlgHom.id _ _, Function.surjective_id,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Concrete polynomial cyclic `BaseSpecializationTower` over `ZMod 5` modulo `(X)`
(`\label{prop:dhi-polynomial-witnesses}`). -/
noncomputable def polyMod5CyclicSpecialization :
    BaseSpecializationTower (ZMod 5)
      (Polynomial (ZMod 5)) (ZMod 5) (ZMod 5) (Polynomial (ZMod 5)) (ZMod 5) :=
  retractionCyclicSpecialization
    { toRingHom := Polynomial.constantCoeff, commutes' := fun _ => Polynomial.coeff_C_zero }
    Polynomial.X
    (Ideal.ext fun _ => Iff.symm (Ideal.mem_span_singleton.trans Polynomial.X_dvd_iff))

/-- Concrete polynomial multiplicity-two `PatchedDeformationHeckeTower` over `ℚ`
(`\label{prop:dhi-polynomial-witnesses}`). -/
noncomputable def polyRatRankTwoTower :
    PatchedDeformationHeckeTower ℚ
      (Polynomial ℚ) (Polynomial ℚ) (Polynomial ℚ) (Polynomial ℚ × Polynomial ℚ) :=
  ⟨AlgHom.id _ _, Function.surjective_id, AlgHom.id _ _, Function.surjective_id,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Concrete polynomial multiplicity-two `BaseSpecializationTower` over `ℚ` modulo `(X)`
(`\label{prop:dhi-polynomial-witnesses}`). -/
noncomputable def polyRatRankTwoSpecialization :
    BaseSpecializationTower ℚ
      (Polynomial ℚ) ℚ ℚ (Polynomial ℚ × Polynomial ℚ) (ℚ × ℚ) :=
  retractionRankTwoSpecialization
    { toRingHom := Polynomial.constantCoeff, commutes' := fun _ => Polynomial.coeff_C_zero }
    Polynomial.X
    (Ideal.ext fun _ => Iff.symm (Ideal.mem_span_singleton.trans Polynomial.X_dvd_iff))

/-- Verification of Krull dimension `1`, support dimension `1`, and base-level descent for both
polynomial witnesses (`\label{prop:dhi-polynomial-witnesses}`). -/
theorem polynomial_cyclic_and_rankTwo_witnesses :
    ringKrullDim (Polynomial (ZMod 5)) = (1 : WithBot ℕ∞) ∧
      Module.supportDim (Polynomial (ZMod 5)) (Polynomial (ZMod 5)) = (1 : WithBot ℕ∞) ∧
      ringKrullDim (Polynomial ℚ) = (1 : WithBot ℕ∞) ∧
      Module.supportDim (Polynomial ℚ) (Polynomial ℚ × Polynomial ℚ) = (1 : WithBot ℕ∞) ∧
      Nonempty ((Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ) × (ℚ ≃ₐ[ℚ] ℚ)) := by
  have hd5 : ringKrullDim (Polynomial (ZMod 5)) = (1 : WithBot ℕ∞) := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    rfl
  have hs5 : Module.supportDim (Polynomial (ZMod 5)) (Polynomial (ZMod 5)) = (1 : WithBot ℕ∞) := by
    rw [Module.supportDim_self_eq_ringKrullDim, hd5]
  have hdQ : ringKrullDim (Polynomial ℚ) = (1 : WithBot ℕ∞) := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    rfl
  have hannQ : Module.annihilator (Polynomial ℚ) (Polynomial ℚ × Polynomial ℚ) = ⊥ := by
    refine eq_bot_iff.mpr fun p hp => ?_
    have hp1 := congr_arg Prod.fst (Module.mem_annihilator.mp hp (1, 0))
    simpa using hp1
  have hsQ : Module.supportDim (Polynomial ℚ) (Polynomial ℚ × Polynomial ℚ) = (1 : WithBot ℕ∞) := by
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator, hannQ,
      ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (Polynomial ℚ)), hdQ]
  have hdimQ :
      (1 : WithBot ℕ∞) ≤ Module.supportDim (Polynomial ℚ) (Polynomial ℚ × Polynomial ℚ) := by
    rw [hsQ]
  exact ⟨hd5, hs5, hdQ, hsQ,
    ⟨diamondPatchedToBaseAlgEquiv polyRatRankTwoTower
      polyRatRankTwoSpecialization hdQ hdimQ⟩⟩

/-! #### Sharpness counterexample: excess tangent generator ($g > r$) -/

/-- Two-variable polynomial presentation ring `(ZMod 5)[X][Y]` of Krull dimension `2`
(`\label{thm:dhi-excess-generator-counterexample}`). -/
abbrev ExcessPresRing : Type := Polynomial (Polynomial (ZMod 5))

/-- Deformed ring `ExcessPresRing ⧸ span {Y ^ 2}` with nonzero nilpotent tangent excess
(`\label{thm:dhi-excess-generator-counterexample}`). -/
abbrev ExcessDeformRing : Type :=
  ExcessPresRing ⧸ Ideal.span {(Polynomial.X : ExcessPresRing) ^ 2}

/-- Reduced Hecke quotient `ExcessPresRing ⧸ span {Y} ≅ (ZMod 5)[X]` of support dimension `1`
(`\label{thm:dhi-excess-generator-counterexample}`). -/
abbrev ExcessHeckeRing : Type := ExcessPresRing ⧸ Ideal.span {(Polynomial.X : ExcessPresRing)}

/-- Surjective `ZMod 5`-algebra modularity map `ExcessDeformRing →ₐ[ZMod 5] ExcessHeckeRing`
(`\label{thm:dhi-excess-generator-counterexample}`). -/
noncomputable def excessModAlgHom : ExcessDeformRing →ₐ[ZMod 5] ExcessHeckeRing :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : ExcessPresRing) ^ 2})
    (Ideal.Quotient.mkₐ (ZMod 5) (Ideal.span {(Polynomial.X : ExcessPresRing)}))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
      (((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_span_singleton.mpr ⟨Polynomial.X, sq (Polynomial.X : ExcessPresRing)⟩)) ha))

/-- Scalar `ExcessDeformRing`-module structure on `ExcessHeckeRing` induced by `excessModAlgHom`
(`\label{thm:dhi-excess-generator-counterexample}`). -/
noncomputable local instance instModuleExcessDeformHecke :
    Module ExcessDeformRing ExcessHeckeRing :=
  Module.compHom ExcessHeckeRing excessModAlgHom.toRingHom

/-- Valid `PatchedDeformationHeckeTower` with `g > r` (`ringKrullDim = 2 > 1 = supportDim`)
exhibiting non-injectivity of `modMap` (`\label{thm:dhi-excess-generator-counterexample}`). -/
noncomputable def excessGeneratorMod5Tower :
    PatchedDeformationHeckeTower (ZMod 5)
      ExcessPresRing ExcessDeformRing ExcessHeckeRing ExcessHeckeRing where
  pres := Ideal.Quotient.mkₐ (ZMod 5) (Ideal.span {(Polynomial.X : ExcessPresRing) ^ 2})
  pres_surjective := Ideal.Quotient.mk_surjective
  modMap := excessModAlgHom
  modMap_surjective := fun t => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  pres_smul _ _ := rfl
  modMap_smul _ _ := rfl

/-- **Sharpness of Wiles's Numerical Bound (`defect_excess_generator_non_isomorphism`)**
(`\label{thm:dhi-excess-generator-counterexample}`): when `ringKrullDim ExcessPresRing = 2` while
`Module.supportDim ExcessPresRing ExcessHeckeRing = 1 < 2`, `ker(modMap) ≠ ⊥` and `R_inf` fails
to be reduced. -/
theorem defect_excess_generator_non_isomorphism :
    ringKrullDim ExcessPresRing = (2 : WithBot ℕ∞) ∧
      Module.supportDim ExcessPresRing ExcessHeckeRing = (1 : WithBot ℕ∞) ∧
      Module.supportDim ExcessPresRing ExcessHeckeRing < ringKrullDim ExcessPresRing ∧
      RingHom.ker excessGeneratorMod5Tower.modMap.toRingHom ≠ ⊥ ∧
      ¬ Function.Injective excessGeneratorMod5Tower.modMap ∧
      ¬ IsReduced ExcessDeformRing := by
  have hdim_base : ringKrullDim (Polynomial (ZMod 5)) = (1 : WithBot ℕ∞) := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    rfl
  have hdim_A : ringKrullDim ExcessPresRing = (2 : WithBot ℕ∞) := by
    change ringKrullDim (Polynomial (Polynomial (ZMod 5))) = (2 : WithBot ℕ∞)
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, hdim_base]
    rfl
  have hdim_M : Module.supportDim ExcessPresRing ExcessHeckeRing = (1 : WithBot ℕ∞) := by
    change Module.supportDim ExcessPresRing
        (ExcessPresRing ⧸ Ideal.span {(Polynomial.X : ExcessPresRing)}) = (1 : WithBot ℕ∞)
    rw [Module.supportDim_quotient_eq_ringKrullDim]
    let retSpec := retractionCyclicSpecialization
      (O := Polynomial (ZMod 5)) (R_inf := ExcessPresRing)
      { toRingHom := Polynomial.constantCoeff, commutes' := fun _ => Polynomial.coeff_C_zero }
      Polynomial.X
      (Ideal.ext fun _ => Iff.symm (Ideal.mem_span_singleton.trans Polynomial.X_dvd_iff))
    exact (ringKrullDim_eq_of_ringEquiv retSpec.quotEquiv.toRingEquiv).trans hdim_base
  have hlt : Module.supportDim ExcessPresRing ExcessHeckeRing < ringKrullDim ExcessPresRing := by
    rw [hdim_M, hdim_A]
    decide
  let yBar : ExcessDeformRing :=
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ExcessPresRing) ^ 2}) Polynomial.X
  have hy_ne : yBar ≠ 0 := fun hy0 => by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy0)
    have hcoeff := congr_arg (fun f : ExcessPresRing => f.coeff 1) hq
    simp [Polynomial.coeff_X_pow_mul'] at hcoeff
  have hy_ker : yBar ∈ RingHom.ker excessGeneratorMod5Tower.modMap.toRingHom :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hker_ne : RingHom.ker excessGeneratorMod5Tower.modMap.toRingHom ≠ ⊥ := fun hbot => by
    rw [hbot, Submodule.mem_bot] at hy_ker
    exact hy_ne hy_ker
  have hnot_inj : ¬ Function.Injective excessGeneratorMod5Tower.modMap :=
    fun hinj => hker_ne ((RingHom.injective_iff_ker_eq_bot _).mp hinj)
  have hy_sq : yBar ^ 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hnot_red : ¬ IsReduced ExcessDeformRing := fun _ => hy_ne (IsNilpotent.eq_zero ⟨2, hy_sq⟩)
  exact ⟨hdim_A, hdim_M, hlt, hker_ne, hnot_inj, hnot_red⟩

end ConcreteWitnesses

end NumberTheory.GaloisRepresentations.PatchedModuleFlatness.DeformationHeckeIso
