module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteGraphInter

import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Localization.NormTrace
import TauCeti.FieldTheory.FunctionField.AffineModel.Extension
import TauCeti.FieldTheory.FunctionField.Place.Extension.IntegralBasis.Basic
import TauCeti.RingTheory.Norm.Quotient
import TauCeti.RingTheory.NormTrace.Pi

/-!
# Residue-Norm Product Formula for Function Field Extensions

This module proves the residue-norm product formula for finite separable extensions of algebraic
function fields:

* `idealQuotAlgebra`: induced `(R ⧸ I)`-algebra structure on `S ⧸ J` whenever `I · S ≤ J`.
* `algebra_norm_quotient_pow`: over a field `R ⧸ I`, the norm of `x mod 𝔮^n` in `S ⧸ 𝔮^n` equals
  the `n`-th power of the norm of `x mod 𝔮` in `S ⧸ 𝔮`.
* `residue_norm_eq_prod_pow`: for a finite separable extension `F' / F` of function fields over `k`,
  a place `P : Place k F`, and an element `a : F'` regular at every place `P' | P`,
  `res_P (Norm_{F'/F} a) = ∏_{P' | P} (Norm_{κ(P')/κ(P)} (res_{P'} a)) ^ e(P' | P)`.

## References
* M. Deuring, *Arithmetische Theorie der Korrespondenzen algebraischer Funktionenkörper I*,
  J. Reine Angew. Math. **177** (1937), 161–191.
* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009).
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators nonZeroDivisors

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

section ResidueNorm

/-- Induced `(R ⧸ I)`-algebra structure on `S ⧸ J` whenever `I.map (algebraMap R S) ≤ J`. -/
@[instance_reducible, expose]
noncomputable def idealQuotAlgebra {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) (J : Ideal S) (hIJ : I.map (algebraMap R S) ≤ J) : Algebra (R ⧸ I) (S ⧸ J) :=
  (Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp (algebraMap R S)) fun r hr ↦ by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hIJ (Ideal.mem_map_of_mem _ hr)).toAlgebra

theorem idealQuotAlgebra_algebraMap_mk {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) (J : Ideal S) (hIJ : I.map (algebraMap R S) ≤ J) (r : R) :
    let _ := idealQuotAlgebra I J hIJ
    algebraMap (R ⧸ I) (S ⧸ J) (Ideal.Quotient.mk I r) =
      Ideal.Quotient.mk J (algebraMap R S r) := rfl

/-- Over a field `K = R ⧸ I`, the norm of `x mod 𝔮^n` in `S ⧸ 𝔮^n` equals the `n`-th power of the
norm of `x mod 𝔮` in `S ⧸ 𝔮`, for any nonzero prime `𝔮` of a Dedekind domain `S` with
`I · S ≤ 𝔮^e` (`e > 0`) and `n ≤ e`. -/
theorem algebra_norm_quotient_pow {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain S]
    [Algebra R S] (I : Ideal R) [I.IsMaximal] (𝔮 : Ideal S) (h𝔮 : Prime 𝔮) {e : ℕ}
    (he : 0 < e) (hI : I.map (algebraMap R S) ≤ 𝔮 ^ e)
    (hfin1 : let _ := idealQuotAlgebra I 𝔮 (hI.trans (Ideal.pow_le_self (Nat.ne_of_gt he)))
      Module.Finite (R ⧸ I) (S ⧸ 𝔮))
    (n : ℕ) (hn : n ≤ e) :
    let hIn : I.map (algebraMap R S) ≤ 𝔮 ^ n := hI.trans (Ideal.pow_le_pow_right hn)
    let _ := idealQuotAlgebra I (𝔮 ^ n) hIn
    Module.Finite (R ⧸ I) (S ⧸ 𝔮 ^ n) ∧
      ∀ x : S,
        Algebra.norm (R ⧸ I) (Ideal.Quotient.mk (𝔮 ^ n) x) =
          (let _ := idealQuotAlgebra I 𝔮 (hI.trans (Ideal.pow_le_self (Nat.ne_of_gt he)))
          Algebra.norm (R ⧸ I) (Ideal.Quotient.mk 𝔮 x)) ^ n := by
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I
  have h𝔮_prime : 𝔮.IsPrime := Ideal.isPrime_of_prime h𝔮
  have h𝔮_ne_bot : 𝔮 ≠ ⊥ := h𝔮.ne_zero
  have h𝔮_max : 𝔮.IsMaximal := h𝔮_prime.isMaximal h𝔮_ne_bot
  have hI1 : I.map (algebraMap R S) ≤ 𝔮 := hI.trans (Ideal.pow_le_self (Nat.ne_of_gt he))
  induction n with
  | zero =>
    have hIn : I.map (algebraMap R S) ≤ 𝔮 ^ 0 := hI.trans (Ideal.pow_le_pow_right hn)
    let _ := idealQuotAlgebra I (𝔮 ^ 0) hIn
    have hsub : Subsingleton (S ⧸ 𝔮 ^ 0) :=
      Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero]; exact Ideal.one_eq_top)
    refine ⟨⟨⟨∅, by ext y; simp [Subsingleton.elim y 0]⟩⟩, fun x ↦ ?_⟩
    rw [Algebra.norm_apply]
    exact (LinearMap.det_eq_one_of_subsingleton _).trans (pow_zero _).symm
  | succ n ih =>
    have hne : n ≤ e := Nat.le_of_succ_le hn
    have hIn : I.map (algebraMap R S) ≤ 𝔮 ^ n := hI.trans (Ideal.pow_le_pow_right hne)
    have hIn1 : I.map (algebraMap R S) ≤ 𝔮 ^ (n + 1) := hI.trans (Ideal.pow_le_pow_right hn)
    let _ : Algebra (R ⧸ I) (S ⧸ 𝔮 ^ n) := idealQuotAlgebra I (𝔮 ^ n) hIn
    let _ : Algebra (R ⧸ I) (S ⧸ 𝔮 ^ (n + 1)) := idealQuotAlgebra I (𝔮 ^ (n + 1)) hIn1
    let _ : Algebra (R ⧸ I) (S ⧸ 𝔮) := idealQuotAlgebra I 𝔮 hI1
    have _ : Module.Finite (R ⧸ I) (S ⧸ 𝔮) := hfin1
    obtain ⟨hfin_n, hnorm_n⟩ := ih hne
    have _ : Module.Finite (R ⧸ I) (S ⧸ 𝔮 ^ n) := hfin_n
    have hle_pow : 𝔮 ^ (n + 1) ≤ 𝔮 ^ n := Ideal.pow_le_pow_right (Nat.le_succ n)
    have hlt_pow : 𝔮 ^ (n + 1) < 𝔮 ^ n := by
      refine lt_of_le_of_ne hle_pow fun heq ↦ h𝔮_max.ne_top ?_
      have h1 : 𝔮 ^ n * 𝔮 = 𝔮 ^ n * ⊤ := by rw [← pow_succ, heq, Ideal.mul_top]
      exact mul_left_cancel₀ (pow_ne_zero n h𝔮_ne_bot) h1
    obtain ⟨p, hp_mem, hp_not⟩ : ∃ p ∈ 𝔮 ^ n, p ∉ 𝔮 ^ (n + 1) :=
      Set.not_subset.mp fun hsub ↦ hlt_pow.not_ge hsub
    have hsup : Ideal.span {p} ⊔ 𝔮 ^ (n + 1) = 𝔮 ^ n := by
      have hL_le : Ideal.span {p} ⊔ 𝔮 ^ (n + 1) ≤ 𝔮 ^ n :=
        sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hp_mem) hle_pow
      obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hL_le
      have hJ_dvd : J ∣ 𝔮 := by
        have h1 : 𝔮 ^ n * J ∣ 𝔮 ^ n * 𝔮 := by
          rw [← hJ, ← pow_succ]; exact Ideal.dvd_iff_le.mpr le_sup_right
        exact (mul_dvd_mul_iff_left (pow_ne_zero n h𝔮_ne_bot)).mp h1
      by_cases hJtop : J = ⊤
      · rw [hJ, hJtop, Ideal.mul_top]
      · exfalso
        have hJeq : 𝔮 = J := h𝔮_max.eq_of_le hJtop (Ideal.dvd_iff_le.mp hJ_dvd)
        have hp1 : p ∈ Ideal.span {p} ⊔ 𝔮 ^ (n + 1) :=
          (le_sup_left : Ideal.span {p} ≤ Ideal.span {p} ⊔ 𝔮 ^ (n + 1))
            (Ideal.subset_span (Set.mem_singleton p))
        rw [hJ, ← hJeq, ← pow_succ] at hp1
        exact hp_not hp1
    have hmul_mem_iff : ∀ r : S, r * p ∈ 𝔮 ^ (n + 1) ↔ r ∈ 𝔮 := fun r ↦ by
      constructor
      · intro hrp
        obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hp_mem)
        have hB_not : ¬ (𝔮 ∣ B) := fun hdiv ↦ hp_not <| by
          have : 𝔮 ^ (n + 1) ∣ Ideal.span {p} := by
            rw [hB, pow_succ]; exact mul_dvd_mul_left (𝔮 ^ n) hdiv
          exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp this)
        have hdiv_prod : 𝔮 ^ (n + 1) ∣ Ideal.span {r} * Ideal.span {p} := by
          rw [Ideal.span_singleton_mul_span_singleton]
          exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hrp)
        rw [pow_succ, hB, mul_left_comm] at hdiv_prod
        have h𝔮_dvd : 𝔮 ∣ Ideal.span {r} * B :=
          (mul_dvd_mul_iff_left (pow_ne_zero n h𝔮_ne_bot)).mp hdiv_prod
        rcases h𝔮.dvd_or_dvd h𝔮_dvd with hr | hB'
        · exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hr)
        · exact (hB_not hB').elim
      · intro hr
        rw [pow_succ']
        exact Ideal.mul_mem_mul hr hp_mem
    let πRing : (S ⧸ 𝔮 ^ (n + 1)) →+* (S ⧸ 𝔮 ^ n) := Ideal.Quotient.factor hle_pow
    let π : (S ⧸ 𝔮 ^ (n + 1)) →ₗ[R ⧸ I] (S ⧸ 𝔮 ^ n) :=
      { toFun := πRing
        map_add' := πRing.map_add
        map_smul' := fun c y ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
          rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def,
            idealQuotAlgebra_algebraMap_mk, idealQuotAlgebra_algebraMap_mk, ← map_mul]
          rfl }
    have hπ_surj : Function.Surjective π := Ideal.Quotient.factor_surjective hle_pow
    let W : Submodule (R ⧸ I) (S ⧸ 𝔮 ^ (n + 1)) := LinearMap.ker π
    have hW_mem : ∀ s : S, Ideal.Quotient.mk (𝔮 ^ (n + 1)) s ∈ W ↔ s ∈ 𝔮 ^ n := fun s ↦ by
      change πRing (Ideal.Quotient.mk (𝔮 ^ (n + 1)) s) = 0 ↔ s ∈ 𝔮 ^ n
      exact Ideal.Quotient.eq_zero_iff_mem
    let φRing : (S ⧸ 𝔮) →ₗ[R ⧸ I] W :=
      { toFun := Quotient.lift (fun r : S ↦
          (⟨Ideal.Quotient.mk (𝔮 ^ (n + 1)) (r * p),
            (hW_mem _).mpr (Ideal.mul_mem_left _ r hp_mem)⟩ : W)) fun r₁ r₂ hrel ↦ by
          have hsub : r₁ - r₂ ∈ 𝔮 := (Submodule.quotientRel_def 𝔮).mp hrel
          apply Subtype.ext
          change Ideal.Quotient.mk (𝔮 ^ (n + 1)) (r₁ * p) =
            Ideal.Quotient.mk (𝔮 ^ (n + 1)) (r₂ * p)
          rw [Ideal.Quotient.eq, ← sub_mul]
          exact (hmul_mem_iff _).mpr hsub
        map_add' := fun a b ↦ by
          obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective b
          apply Subtype.ext
          change Ideal.Quotient.mk (𝔮 ^ (n + 1)) ((r₁ + r₂) * p) =
            Ideal.Quotient.mk (𝔮 ^ (n + 1)) (r₁ * p) + Ideal.Quotient.mk (𝔮 ^ (n + 1)) (r₂ * p)
          rw [add_mul, map_add]
        map_smul' := fun c a ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
          apply Subtype.ext
          change Ideal.Quotient.mk (𝔮 ^ (n + 1)) ((algebraMap R S r * s) * p) =
            Ideal.Quotient.mk (𝔮 ^ (n + 1)) (algebraMap R S r) *
              Ideal.Quotient.mk (𝔮 ^ (n + 1)) (s * p)
          rw [mul_assoc, map_mul] }
    have hφ_bij : Function.Bijective φRing := by
      constructor
      · intro a₁ a₂ h
        obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective a₁
        obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective a₂
        have h1 : Ideal.Quotient.mk (𝔮 ^ (n + 1)) (r₁ * p) =
            Ideal.Quotient.mk (𝔮 ^ (n + 1)) (r₂ * p) := congrArg Subtype.val h
        rw [Ideal.Quotient.eq, ← sub_mul, hmul_mem_iff] at h1
        exact Ideal.Quotient.eq.mpr h1
      · rintro ⟨w, hw⟩
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
        have hy : y ∈ Ideal.span {p} ⊔ 𝔮 ^ (n + 1) := by rw [hsup]; exact (hW_mem y).mp hw
        obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
        refine ⟨Ideal.Quotient.mk 𝔮 r, Subtype.ext ?_⟩
        change Ideal.Quotient.mk (𝔮 ^ (n + 1)) (r * p) =
          Ideal.Quotient.mk (𝔮 ^ (n + 1)) (p * r + z)
        rw [Ideal.Quotient.eq, show r * p - (p * r + z) = -z by ring]
        exact neg_mem hz
    let eW : (S ⧸ 𝔮) ≃ₗ[R ⧸ I] W := LinearEquiv.ofBijective φRing hφ_bij
    let eQ : ((S ⧸ 𝔮 ^ (n + 1)) ⧸ W) ≃ₗ[R ⧸ I] (S ⧸ 𝔮 ^ n) :=
      π.quotKerEquivOfSurjective hπ_surj
    have _ : Module.Finite (R ⧸ I) W := Module.Finite.equiv eW
    have _ : Module.Finite (R ⧸ I) ((S ⧸ 𝔮 ^ (n + 1)) ⧸ W) :=
      Module.Finite.equiv eQ.symm
    have _ : Module.Free (R ⧸ I) W := Module.Free.of_divisionRing _ _
    have _ : Module.Free (R ⧸ I) ((S ⧸ 𝔮 ^ (n + 1)) ⧸ W) := Module.Free.of_divisionRing _ _
    have hfin_n1 : Module.Finite (R ⧸ I) (S ⧸ 𝔮 ^ (n + 1)) :=
      Module.Finite.of_submodule_quotient W
    refine ⟨hfin_n1, fun x ↦ ?_⟩
    let L : (S ⧸ 𝔮 ^ (n + 1)) →ₗ[R ⧸ I] (S ⧸ 𝔮 ^ (n + 1)) :=
      Algebra.lmul (R ⧸ I) (S ⧸ 𝔮 ^ (n + 1)) (Ideal.Quotient.mk (𝔮 ^ (n + 1)) x)
    have hLW : W ≤ W.comap L := fun w hw ↦ by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
      change Ideal.Quotient.mk (𝔮 ^ (n + 1)) (x * y) ∈ W
      exact (hW_mem _).mpr (Ideal.mul_mem_left _ x ((hW_mem y).mp hw))
    have hdet := LinearMap.det_eq_det_mul_det W L hLW
    have hconjW : L.restrict hLW =
        eW.conj (Algebra.lmul (R ⧸ I) (S ⧸ 𝔮) (Ideal.Quotient.mk 𝔮 x)) := by
      apply LinearMap.ext; intro w
      obtain ⟨a, rfl⟩ := eW.surjective w
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      apply Subtype.ext
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
      change Ideal.Quotient.mk (𝔮 ^ (n + 1)) x * Ideal.Quotient.mk (𝔮 ^ (n + 1)) (r * p) =
        Ideal.Quotient.mk (𝔮 ^ (n + 1)) ((x * r) * p)
      rw [← map_mul, mul_assoc]
    have hconjQ : W.mapQ W L hLW =
        eQ.symm.conj (Algebra.lmul (R ⧸ I) (S ⧸ 𝔮 ^ n) (Ideal.Quotient.mk (𝔮 ^ n) x)) := by
      apply LinearMap.ext; intro q
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective W q
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply eQ.injective
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
      change πRing (Ideal.Quotient.mk (𝔮 ^ (n + 1)) (x * s)) =
        Ideal.Quotient.mk (𝔮 ^ n) x * πRing (Ideal.Quotient.mk (𝔮 ^ (n + 1)) s)
      rw [map_mul, map_mul]; rfl
    rw [Algebra.norm_apply]
    change L.det = _
    rw [hdet, hconjW, hconjQ]
    change LinearMap.det (eW.toLinearMap ∘ₗ
          Algebra.lmul (R ⧸ I) (S ⧸ 𝔮) (Ideal.Quotient.mk 𝔮 x) ∘ₗ eW.symm.toLinearMap) *
        LinearMap.det (eQ.symm.toLinearMap ∘ₗ
          Algebra.lmul (R ⧸ I) (S ⧸ 𝔮 ^ n) (Ideal.Quotient.mk (𝔮 ^ n) x) ∘ₗ
          eQ.symm.symm.toLinearMap) = _
    rw [LinearMap.det_conj, LinearMap.det_conj, ← Algebra.norm_apply, ← Algebra.norm_apply,
      hnorm_n x, pow_succ']

/-- Transport of residue fields along an equality of places. -/
@[expose] noncomputable def residueEquivOfEq {k F : Type*} [Field k] [Field F] [Algebra k F]
    {P₁ P₂ : Place k F} (h : P₁ = P₂) : P₁.ResidueField ≃+* P₂.ResidueField := by
  subst h; exact RingEquiv.refl _

@[simp]
theorem residueEquivOfEq_rfl {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F) :
    residueEquivOfEq (rfl : P = P) = RingEquiv.refl P.ResidueField := rfl

private theorem residueEquivOfEq_symm_residue {k F : Type*} [Field k] [Field F] [Algebra k F]
    {P₁ P₂ : Place k F} (h : P₁ = P₂) (r : P₂.integers) :
    (residueEquivOfEq h).symm (IsLocalRing.residue P₂.integers r) =
      IsLocalRing.residue P₁.integers ⟨r.1, h.symm ▸ r.2⟩ := by
  subst h; rfl

private theorem idealQuotAlgebra_finite {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] (I : Ideal R) (J : Ideal S) (hIJ : I.map (algebraMap R S) ≤ J) :
    let _ := idealQuotAlgebra I J hIJ
    Module.Finite (R ⧸ I) (S ⧸ J) := by
  let _ := idealQuotAlgebra I J hIJ
  have _ : IsScalarTower R (R ⧸ I) (S ⧸ J) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Finite R (S ⧸ J) := Module.Finite.of_surjective
    (IsScalarTower.toAlgHom R S (S ⧸ J)).toLinearMap Ideal.Quotient.mk_surjective
  exact Module.Finite.of_restrictScalars_finite R (R ⧸ I) (S ⧸ J)

section LocalModel

attribute [local instance 10] Place.algebraIntegersExtension Place.isScalarTowerIntegersExtension

private theorem norm_quotient_ideal_eq_prod_factors {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain S] [Algebra R S] [Module.Finite R S]
    (m : Ideal R) [m.IsMaximal] (hI_ne : m.map (algebraMap R S) ≠ ⊥)
    [Algebra (R ⧸ m) (S ⧸ m.map (algebraMap R S))]
    (hmk : ∀ r : R, algebraMap (R ⧸ m) (S ⧸ m.map (algebraMap R S)) (Ideal.Quotient.mk m r) =
      Ideal.Quotient.mk (m.map (algebraMap R S)) (algebraMap R S r))
    (aS : S) :
    let I : Ideal S := m.map (algebraMap R S)
    let fac := (UniqueFactorizationMonoid.normalizedFactors I).toFinset
    let e_of : fac → ℕ := fun 𝔮 ↦ Multiset.count 𝔮.1 (UniqueFactorizationMonoid.normalizedFactors I)
    have hprod_eq : ∏ 𝔮 : fac, 𝔮.1 ^ e_of 𝔮 = I := by
      calc (∏ 𝔮 : fac, 𝔮.1 ^ e_of 𝔮) =
            ∏ 𝔮 ∈ fac, 𝔮 ^ (UniqueFactorizationMonoid.normalizedFactors I).count 𝔮 :=
          fac.prod_coe_sort fun 𝔮 ↦ 𝔮 ^ (UniqueFactorizationMonoid.normalizedFactors I).count 𝔮
        _ = ((UniqueFactorizationMonoid.normalizedFactors I).map id).prod :=
          (Finset.prod_multiset_map_count (UniqueFactorizationMonoid.normalizedFactors I) id).symm
        _ = (UniqueFactorizationMonoid.normalizedFactors I).prod := by rw [Multiset.map_id]
        _ = I := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI_ne)
    have hle_fac : ∀ 𝔮 : fac, I ≤ 𝔮.1 ^ e_of 𝔮 := fun 𝔮 ↦
      Ideal.dvd_iff_le.mp (hprod_eq ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ 𝔮))
    let _ : ∀ 𝔮 : fac, Algebra (R ⧸ m) (S ⧸ 𝔮.1 ^ e_of 𝔮) :=
      fun 𝔮 ↦ idealQuotAlgebra m (𝔮.1 ^ e_of 𝔮) (hle_fac 𝔮)
    Algebra.norm (R ⧸ m) (Ideal.Quotient.mk I aS) =
      ∏ 𝔮 : fac, Algebra.norm (R ⧸ m) (Ideal.Quotient.mk (𝔮.1 ^ e_of 𝔮) aS) := by
  classical
  intro I fac e_of hprod_eq hle_fac _
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  let crtRing : (S ⧸ I) ≃+* ∀ 𝔮 : fac, S ⧸ 𝔮.1 ^ e_of 𝔮 :=
    IsDedekindDomain.quotientEquivPiOfProdEq I (fun 𝔮 : fac ↦ 𝔮.1) e_of
      (fun 𝔮 ↦ UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮.1
        (Multiset.mem_toFinset.mp 𝔮.2))
      (fun _ _ hij ↦ Subtype.coe_injective.ne hij) hprod_eq
  let crtAlg : (S ⧸ I) ≃ₐ[R ⧸ m] ∀ 𝔮 : fac, S ⧸ 𝔮.1 ^ e_of 𝔮 :=
    AlgEquiv.ofRingEquiv (f := crtRing) fun c ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [hmk r]
      ext 𝔮; rfl
  have _ : ∀ 𝔮 : fac, Module.Finite (R ⧸ m) (S ⧸ 𝔮.1 ^ e_of 𝔮) :=
    fun 𝔮 ↦ idealQuotAlgebra_finite m (𝔮.1 ^ e_of 𝔮) (hle_fac 𝔮)
  have _ : ∀ 𝔮 : fac, Module.Free (R ⧸ m) (S ⧸ 𝔮.1 ^ e_of 𝔮) :=
    fun _ ↦ Module.Free.of_divisionRing _ _
  rw [← Algebra.norm_eq_of_algEquiv crtAlg, TauCeti.Algebra.norm_pi]
  rfl

private theorem norm_quotient_prime_eq_residue {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra F F'] [Algebra k F'] [IsScalarTower k F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (P : Place k F) (P' : Place k F') (hP'_res : P'.restrict k F = P)
    (a : F') (haP' : a ∈ P'.integers) (ha_int : IsIntegral P.integers a)
    (𝔮 : Ideal (integralClosure P.integers F'))
    (hI1 : (IsLocalRing.maximalIdeal P.integers).map
      (algebraMap P.integers (integralClosure P.integers F')) ≤ 𝔮)
    (hS_P' : ∀ s : integralClosure P.integers F',
      algebraMap (integralClosure P.integers F') F' s ∈ P'.integers)
    (h𝔮_center : (P'.center hS_P').asIdeal = 𝔮) :
    let R := P.integers
    let S := integralClosure R F'
    let _ : Algebra (R ⧸ IsLocalRing.maximalIdeal R) (S ⧸ 𝔮) :=
      idealQuotAlgebra (IsLocalRing.maximalIdeal R) 𝔮 hI1
    Algebra.norm (R ⧸ IsLocalRing.maximalIdeal R)
        (Ideal.Quotient.mk 𝔮 (⟨a, ha_int⟩ : S)) =
      residueEquivOfEq hP'_res
        (Algebra.norm (P'.restrict k F).ResidueField
          (IsLocalRing.residue P'.integers ⟨a, haP'⟩)) := by
  let R := P.integers
  let S := integralClosure R F'
  let _ : Algebra (R ⧸ IsLocalRing.maximalIdeal R) (S ⧸ 𝔮) :=
    idealQuotAlgebra (IsLocalRing.maximalIdeal R) 𝔮 hI1
  let eResRing : (S ⧸ 𝔮) ≃+* P'.ResidueField :=
    (Ideal.quotEquivOfEq h𝔮_center.symm).trans (P'.quotientRingEquivResidueField hS_P')
  let eBase : (R ⧸ IsLocalRing.maximalIdeal R) ≃+* (P'.restrict k F).ResidueField :=
    (RingEquiv.refl (R ⧸ IsLocalRing.maximalIdeal R)).trans (residueEquivOfEq hP'_res).symm
  have hcomm : (algebraMap (P'.restrict k F).ResidueField P'.ResidueField).comp eBase.toRingHom =
      eResRing.toRingHom.comp (algebraMap (R ⧸ IsLocalRing.maximalIdeal R) (S ⧸ 𝔮)) := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ ?_)
    symm
    change P'.quotientRingEquivResidueField hS_P'
        (Ideal.Quotient.mk (P'.center hS_P').asIdeal (algebraMap R S r)) =
      algebraMap (P'.restrict k F).ResidueField P'.ResidueField
        ((residueEquivOfEq hP'_res).symm (IsLocalRing.residue R r))
    rw [Place.quotientRingEquivResidueField_mk, Place.residueRingHom_apply,
      residueEquivOfEq_symm_residue hP'_res r, IsLocalRing.ResidueField.algebraMap_residue]
    refine congrArg (IsLocalRing.residue P'.integers) (Subtype.ext ?_)
    change algebraMap S F' (algebraMap R S r) = algebraMap F F' r.1
    rw [← IsScalarTower.algebraMap_apply R S F', IsScalarTower.algebraMap_apply R F F']; rfl
  have heq := Algebra.norm_eq_of_equiv_equiv eBase eResRing hcomm
    (Ideal.Quotient.mk 𝔮 (⟨a, ha_int⟩ : S))
  have ha_map : eResRing (Ideal.Quotient.mk 𝔮 (⟨a, ha_int⟩ : S)) =
      IsLocalRing.residue P'.integers ⟨a, haP'⟩ := by
    change P'.quotientRingEquivResidueField hS_P'
        (Ideal.Quotient.mk (P'.center hS_P').asIdeal (⟨a, ha_int⟩ : S)) = _
    rw [Place.quotientRingEquivResidueField_mk, Place.residueRingHom_apply]; rfl
  rw [ha_map] at heq
  exact heq

private theorem norm_quotient_prime_pow_eq_residue_pow {k F F' : Type*} [Field k] [Field F]
    [Field F'] [Algebra k F] [Algebra F F'] [Algebra k F'] [IsScalarTower k F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (P : Place k F) (P' : Place k F') (hP'_res : P'.restrict k F = P)
    (a : F') (haP' : a ∈ P'.integers) (ha_int : IsIntegral P.integers a)
    (𝔮 : Ideal (integralClosure P.integers F')) (hprime : Prime 𝔮)
    (e : ℕ) (he_pos : 0 < e)
    (hle : (IsLocalRing.maximalIdeal P.integers).map
      (algebraMap P.integers (integralClosure P.integers F')) ≤ 𝔮 ^ e)
    (hS_P' : ∀ s : integralClosure P.integers F',
      algebraMap (integralClosure P.integers F') F' s ∈ P'.integers)
    (h𝔮_center : (P'.center hS_P').asIdeal = 𝔮)
    (he_eq : e = Place.ramificationIdx F P')
    [Module.Finite P.integers (integralClosure P.integers F')] :
    let R := P.integers
    let S := integralClosure R F'
    let _ : Algebra (R ⧸ IsLocalRing.maximalIdeal R) (S ⧸ 𝔮 ^ e) :=
      idealQuotAlgebra (IsLocalRing.maximalIdeal R) (𝔮 ^ e) hle
    Algebra.norm (R ⧸ IsLocalRing.maximalIdeal R)
        (Ideal.Quotient.mk (𝔮 ^ e) (⟨a, ha_int⟩ : S)) =
      (residueEquivOfEq hP'_res
        (Algebra.norm (P'.restrict k F).ResidueField
          (IsLocalRing.residue P'.integers ⟨a, haP'⟩))) ^
        Place.ramificationIdx F P' := by
  intro R S _
  have hI1 : (IsLocalRing.maximalIdeal R).map (algebraMap R S) ≤ 𝔮 :=
    hle.trans (Ideal.pow_le_self (Nat.ne_of_gt he_pos))
  let _ : Algebra (R ⧸ IsLocalRing.maximalIdeal R) (S ⧸ 𝔮) :=
    idealQuotAlgebra (IsLocalRing.maximalIdeal R) 𝔮 hI1
  have hfin1 : Module.Finite (R ⧸ IsLocalRing.maximalIdeal R) (S ⧸ 𝔮) :=
    idealQuotAlgebra_finite (IsLocalRing.maximalIdeal R) 𝔮 hI1
  have hpow := (algebra_norm_quotient_pow (IsLocalRing.maximalIdeal R) 𝔮 hprime he_pos
    hle hfin1 e le_rfl).2 (⟨a, ha_int⟩ : S)
  have hnorm_res := norm_quotient_prime_eq_residue P P' hP'_res a haP' ha_int
    𝔮 hI1 hS_P' h𝔮_center
  rw [hpow, hnorm_res, he_eq]
  rfl

private noncomputable def placeRestrictEquivPrimesOver {k F F' : Type*} [Field k] [Field F]
    [Field F'] [Algebra k F] [Algebra F F'] [Algebra k F'] [IsScalarTower k F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] (P : Place k F) :
    let R := P.integers
    let S := integralClosure R F'
    {P' : Place k F' // P'.restrict k F = P} ≃ (IsLocalRing.maximalIdeal R).primesOver S := by
  let R := P.integers
  let S := integralClosure R F'
  let 𝔭 : IsDedekindDomain.HeightOneSpectrum R := P.center (R := R) (fun r ↦ r.2)
  have h𝔭_eq : 𝔭.asIdeal = IsLocalRing.maximalIdeal R := by
    ext r
    change r ∈ (P.center (R := R) (fun r ↦ r.2)).asIdeal ↔ r ∈ IsLocalRing.maximalIdeal R
    rw [Place.mem_maximalIdeal_iff_valuation_lt_one]
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · rw [Place.mem_center_asIdeal_iff_ord_pos P (fun r ↦ r.2) hr,
        P.valuation_lt_one_iff_ord_pos (Subtype.coe_ne_coe.mpr hr)]
      rfl
  have hP_ofPrime : Place.ofPrime k F 𝔭 = P := Place.ofPrime_center k F P (fun r ↦ r.2)
  let _ : Algebra k R :=
    { smul := fun c r ↦ ⟨algebraMap k F c * r.1, mul_mem (P.algebraMap_mem_integers c) r.2⟩
      algebraMap :=
        { toFun := fun c ↦ ⟨algebraMap k F c, P.algebraMap_mem_integers c⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
      commutes' := fun _ _ ↦ Subtype.ext (mul_comm _ _)
      smul_def' := fun _ _ ↦ rfl }
  have _ : IsScalarTower k R F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hkc_mem : ∀ c : k, algebraMap k F' c ∈ S := fun c ↦ by
    have h : IsIntegral R (algebraMap R F' ⟨algebraMap k F c, P.algebraMap_mem_integers c⟩) :=
      isIntegral_algebraMap
    rw [IsScalarTower.algebraMap_apply R F F'] at h
    change IsIntegral R (algebraMap F F' (algebraMap k F c)) at h
    rwa [← IsScalarTower.algebraMap_apply k F F'] at h
  let _ : Algebra k S :=
    { smul := fun c s ↦ ⟨algebraMap k F' c * s.1, mul_mem (hkc_mem c) s.2⟩
      algebraMap :=
        { toFun := fun c ↦ ⟨algebraMap k F' c, hkc_mem c⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
      commutes' := fun _ _ ↦ Subtype.ext (mul_comm _ _)
      smul_def' := fun _ _ ↦ rfl }
  have _ : IsScalarTower k S F' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ((Equiv.subtypeEquivRight fun P' ↦ by rw [hP_ofPrime]).trans
    (Place.restrictOfPrimeEquivPrimesOver (R := R) (S := S) k F 𝔭)).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [h𝔭_eq])

private theorem placeRestrictEquivPrimesOver_apply_coe {k F F' : Type*} [Field k] [Field F]
    [Field F'] [Algebra k F] [Algebra F F'] [Algebra k F'] [IsScalarTower k F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] (P : Place k F)
    (P' : {P' : Place k F' // P'.restrict k F = P})
    (hS_P' : ∀ s : integralClosure P.integers F',
      algebraMap (integralClosure P.integers F') F' s ∈ P'.1.integers) :
    (placeRestrictEquivPrimesOver P P').1 = (P'.1.center hS_P').asIdeal := by
  let R := P.integers
  let S := integralClosure R F'
  let 𝔭 : IsDedekindDomain.HeightOneSpectrum R := P.center (R := R) (fun r ↦ r.2)
  have hP_ofPrime : Place.ofPrime k F 𝔭 = P := Place.ofPrime_center k F P (fun r ↦ r.2)
  let _ : Algebra k R :=
    { smul := fun c r ↦ ⟨algebraMap k F c * r.1, mul_mem (P.algebraMap_mem_integers c) r.2⟩
      algebraMap :=
        { toFun := fun c ↦ ⟨algebraMap k F c, P.algebraMap_mem_integers c⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
      commutes' := fun _ _ ↦ Subtype.ext (mul_comm _ _)
      smul_def' := fun _ _ ↦ rfl }
  have _ : IsScalarTower k R F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hkc_mem : ∀ c : k, algebraMap k F' c ∈ S := fun c ↦ by
    have h : IsIntegral R (algebraMap R F' ⟨algebraMap k F c, P.algebraMap_mem_integers c⟩) :=
      isIntegral_algebraMap
    rw [IsScalarTower.algebraMap_apply R F F'] at h
    change IsIntegral R (algebraMap F F' (algebraMap k F c)) at h
    rwa [← IsScalarTower.algebraMap_apply k F F'] at h
  let _ : Algebra k S :=
    { smul := fun c s ↦ ⟨algebraMap k F' c * s.1, mul_mem (hkc_mem c) s.2⟩
      algebraMap :=
        { toFun := fun c ↦ ⟨algebraMap k F' c, hkc_mem c⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
      commutes' := fun _ _ ↦ Subtype.ext (mul_comm _ _)
      smul_def' := fun _ _ ↦ rfl }
  have _ : IsScalarTower k S F' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact Place.restrictOfPrimeEquivPrimesOver_apply_coe (R := R) (S := S) k F 𝔭
    ⟨P'.1, P'.2.trans hP_ofPrime.symm⟩

/-- **Residue-norm product formula**: for a finite separable extension `F' / F` of function fields
over `k`, a place `P : Place k F`, and an element `a : F'` regular at every place `P'` lying over
`P`, the norm `Algebra.norm F a` is regular at `P` and its residue at `P` equals the product over
all `P' | P` of `(Norm_{κ(P')/κ(P)} (res_{P'} a)) ^ e(P' | P)`. -/
theorem residue_norm_eq_prod_pow {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra F F'] [Algebra k F'] [IsScalarTower k F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (_hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    (P : Place k F) (a : F') (ha : ∀ P' : Place k F', P'.restrict k F = P → a ∈ P'.integers) :
    ∃ hN : Algebra.norm F a ∈ P.integers,
      IsLocalRing.residue P.integers ⟨Algebra.norm F a, hN⟩ =
        ∏ P' ∈ (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset.attach,
          (residueEquivOfEq ((Set.Finite.mem_toFinset _).mp P'.2)
            (Algebra.norm (P'.1.restrict k F).ResidueField
              (IsLocalRing.residue P'.1.integers
                ⟨a, ha P'.1 ((Set.Finite.mem_toFinset _).mp P'.2)⟩))) ^
            Place.ramificationIdx F P'.1 := by
  classical
  let R := P.integers
  let S := integralClosure R F'
  have _ : IsLocalization (Algebra.algebraMapSubmonoid S R⁰) F' :=
    Place.isLocalization_integralClosure F' P
  have _ : Module.Free R S := Module.Free.of_basis (Place.integralClosureFinBasis F' P)
  have _ : Module.Finite R S := Module.Finite.of_basis (Place.integralClosureFinBasis F' P)
  have ha_int : IsIntegral R a :=
    (Place.isIntegral_iff_forall_restrict_eq_mem_integers hF' P).mpr ha
  let aS : S := ⟨a, ha_int⟩
  have hnorm_loc : Algebra.norm F a = algebraMap R F (Algebra.norm R aS) := by
    change Algebra.norm F (algebraMap S F' aS) = _
    exact Algebra.norm_localization R R⁰ aS
  have hN : Algebra.norm F a ∈ P.integers := hnorm_loc ▸ (Algebra.norm R aS).2
  refine ⟨hN, ?_⟩
  have hN_eq : (⟨Algebra.norm F a, hN⟩ : R) = Algebra.norm R aS := Subtype.ext hnorm_loc
  let 𝔭 : IsDedekindDomain.HeightOneSpectrum R := P.center (R := R) (fun r ↦ r.2)
  have h𝔭_eq : 𝔭.asIdeal = IsLocalRing.maximalIdeal R := by
    ext r
    change r ∈ (P.center (R := R) (fun r ↦ r.2)).asIdeal ↔ r ∈ IsLocalRing.maximalIdeal R
    rw [Place.mem_maximalIdeal_iff_valuation_lt_one]
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · rw [Place.mem_center_asIdeal_iff_ord_pos P (fun r ↦ r.2) hr,
        P.valuation_lt_one_iff_ord_pos (Subtype.coe_ne_coe.mpr hr)]
      rfl
  have hP_ofPrime : Place.ofPrime k F 𝔭 = P := Place.ofPrime_center k F P (fun r ↦ r.2)
  let I : Ideal S := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
  have hI_ne : I ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot (h𝔭_eq ▸ 𝔭.ne_bot)
  have hres_norm : IsLocalRing.residue R ⟨Algebra.norm F a, hN⟩ =
      Algebra.norm (R ⧸ IsLocalRing.maximalIdeal R) (Ideal.Quotient.mk I aS) := by
    rw [hN_eq]
    exact (TauCeti.Algebra.norm_quotient_mk (IsLocalRing.maximalIdeal R) aS).symm
  let fac := (UniqueFactorizationMonoid.normalizedFactors I).toFinset
  let e_of : fac → ℕ := fun 𝔮 ↦ Multiset.count 𝔮.1 (UniqueFactorizationMonoid.normalizedFactors I)
  have hprod_eq : ∏ 𝔮 : fac, 𝔮.1 ^ e_of 𝔮 = I := by
    calc
      (∏ 𝔮 : fac, 𝔮.1 ^ e_of 𝔮) =
          ∏ 𝔮 ∈ fac, 𝔮 ^ (UniqueFactorizationMonoid.normalizedFactors I).count 𝔮 :=
        fac.prod_coe_sort fun 𝔮 ↦ 𝔮 ^ (UniqueFactorizationMonoid.normalizedFactors I).count 𝔮
      _ = ((UniqueFactorizationMonoid.normalizedFactors I).map id).prod :=
        (Finset.prod_multiset_map_count (UniqueFactorizationMonoid.normalizedFactors I) id).symm
      _ = (UniqueFactorizationMonoid.normalizedFactors I).prod := by rw [Multiset.map_id]
      _ = I := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI_ne)
  have hle_fac : ∀ 𝔮 : fac, I ≤ 𝔮.1 ^ e_of 𝔮 := fun 𝔮 ↦
    Ideal.dvd_iff_le.mp (hprod_eq ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ 𝔮))
  let _ : ∀ 𝔮 : fac, Algebra (R ⧸ IsLocalRing.maximalIdeal R) (S ⧸ 𝔮.1 ^ e_of 𝔮) :=
    fun 𝔮 ↦ idealQuotAlgebra (IsLocalRing.maximalIdeal R) (𝔮.1 ^ e_of 𝔮) (hle_fac 𝔮)
  have hnorm_crt : Algebra.norm (R ⧸ IsLocalRing.maximalIdeal R) (Ideal.Quotient.mk I aS) =
      ∏ 𝔮 : fac,
        Algebra.norm (R ⧸ IsLocalRing.maximalIdeal R) (Ideal.Quotient.mk (𝔮.1 ^ e_of 𝔮) aS) :=
    norm_quotient_ideal_eq_prod_factors (IsLocalRing.maximalIdeal R) hI_ne (fun _ ↦ rfl) aS
  rw [hres_norm, hnorm_crt]
  let ePlace := placeRestrictEquivPrimesOver (k := k) (F := F) (F' := F') P
  have hmem_fac_iff : ∀ 𝔮 : Ideal S, 𝔮 ∈ fac ↔ 𝔮 ∈ (IsLocalRing.maximalIdeal R).primesOver S :=
    fun 𝔮 ↦ by
      rw [Multiset.mem_toFinset]
      have _ : Module.IsTorsionFree R S := Module.IsTorsionFree.of_smul_eq_zero fun r s hrs ↦ by
        rw [Algebra.smul_def, mul_eq_zero] at hrs
        refine hrs.imp (fun h ↦ (FaithfulSMul.algebraMap_injective R F) ?_) id
        apply (algebraMap F F').injective
        rw [← IsScalarTower.algebraMap_apply R F F', IsScalarTower.algebraMap_apply R S F',
          h, map_zero, map_zero, map_zero]
      exact (Ideal.mem_primesOver_iff_mem_normalizedFactors S (h𝔭_eq ▸ 𝔭.ne_bot)).symm
  refine Finset.prod_bij
    (fun (𝔮 : fac) _ ↦ ⟨(ePlace.symm ⟨𝔮.1, (hmem_fac_iff 𝔮.1).mp 𝔮.2⟩).1,
      (Set.Finite.mem_toFinset _).mpr (ePlace.symm ⟨𝔮.1, (hmem_fac_iff 𝔮.1).mp 𝔮.2⟩).2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun 𝔮₁ _ 𝔮₂ _ h ↦ by
      have hval : (ePlace.symm ⟨𝔮₁.1, (hmem_fac_iff 𝔮₁.1).mp 𝔮₁.2⟩).1 =
          (ePlace.symm ⟨𝔮₂.1, (hmem_fac_iff 𝔮₂.1).mp 𝔮₂.2⟩).1 :=
        congrArg (fun x :
          {x // x ∈ (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset} ↦ x.1) h
      have h2 := ePlace.symm.injective (Subtype.ext hval)
      exact Subtype.ext (congrArg (fun x : (IsLocalRing.maximalIdeal R).primesOver S ↦ x.1) h2))
    (fun P' _ ↦ by
      let q := ePlace ⟨P'.1, (Set.Finite.mem_toFinset _).mp P'.2⟩
      refine ⟨⟨q.1, (hmem_fac_iff q.1).mpr q.2⟩, Finset.mem_univ _, Subtype.ext ?_⟩
      change (ePlace.symm q).1 = P'.1
      rw [Equiv.symm_apply_apply])
    fun 𝔮 _ ↦ ?_
  let P'sub := ePlace.symm ⟨𝔮.1, (hmem_fac_iff 𝔮.1).mp 𝔮.2⟩
  have hS_P' : ∀ s : S, algebraMap S F' s ∈ P'sub.1.integers := fun s ↦
    Place.algebraMap_mem_integers_of_restrict_eq_ofPrime k F 𝔭 (P'sub.2.trans hP_ofPrime.symm) s
  have h𝔮_center : (P'sub.1.center hS_P').asIdeal = 𝔮.1 := by
    have h1 : (ePlace P'sub).1 = 𝔮.1 :=
      congrArg Subtype.val (ePlace.apply_symm_apply ⟨𝔮.1, (hmem_fac_iff 𝔮.1).mp 𝔮.2⟩)
    exact (placeRestrictEquivPrimesOver_apply_coe P P'sub hS_P').symm.trans h1
  have he_eq : e_of 𝔮 = Place.ramificationIdx F P'sub.1 := by
    rw [Place.ramificationIdx_eq_ramificationIdx_center (R := R) (S := S) k F P'sub.1 hS_P',
      h𝔮_center]
    have _ : 𝔮.1.LiesOver (IsLocalRing.maximalIdeal R) := ((hmem_fac_iff 𝔮.1).mp 𝔮.2).2
    exact (Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (IsLocalRing.maximalIdeal R) 𝔮.1 hI_ne).symm
  exact norm_quotient_prime_pow_eq_residue_pow P P'sub.1 P'sub.2 a (ha P'sub.1 P'sub.2) ha_int
    𝔮.1 (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮.1 (Multiset.mem_toFinset.mp 𝔮.2))
    (e_of 𝔮) (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp 𝔮.2))
    (hle_fac 𝔮) hS_P' h𝔮_center he_eq

end LocalModel

end ResidueNorm

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
