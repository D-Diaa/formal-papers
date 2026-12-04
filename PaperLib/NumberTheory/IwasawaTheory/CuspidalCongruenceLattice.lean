module

public import PaperLib.NumberTheory.IwasawaTheory.CongruenceLattice.RibetRefinement
public import PaperLib.NumberTheory.ModularityLifting.HidaFamily.Iwasawa
public import PaperLib.NumberTheory.Padics.KubotaLeopoldt
public import PaperLib.RingTheory.Iwasawa.CongruenceModule

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Mazur–Wiles Cuspidal Eisenstein Congruence Ideal and Concrete Ribet Lattices

Algebraic formalization of the ordinary Hecke–Eisenstein congruence pushout, constant-term
divisibility from Kubota–Leopoldt $p$-adic $L$-series, concrete ground representations, and
sharpness counterexamples for Ribet's lattice refinement (Ribet 1976, Wiles 1990):

1. **Ordinary Hecke–Eisenstein algebra splitting and congruence pushout**:
   `EisensteinHeckeAlgebra`, `EisensteinHeckeAlgebra.cuspidalKernel`,
   `EisensteinHeckeAlgebra.eisensteinIdeal`, `EisensteinHeckeAlgebra.cuspidalEisensteinIdeal`,
   `EisensteinHeckeAlgebra.eisensteinCongruenceIdeal`,
   `EisensteinHeckeAlgebra.cuspidalCongruenceAlgEquiv`,
   `EisensteinHeckeAlgebra.kerCuspidalLinearEquiv`, and constant-term / normalized Eisenstein
   divisibility criteria `EisensteinHeckeAlgebra.eisensteinCongruenceIdeal_le_span_of_constantTerm`
   and `EisensteinHeckeAlgebra.eisensteinCongruenceIdeal_le_span_of_eisensteinLift`.
2. **Fiber-product and Kubota–Leopoldt Bernoulli instances**:
   `congruenceFiberSubalgebra`, `fiberEisensteinHeckeAlgebra`,
   `mazurBernoulliSeries_oneAddPUnit_mem_maximalIdeal`, `mazurBernoulliEisensteinAlgebra`,
   `nontrivial_mazurBernoulliCuspidalQuotient`, `polyEisensteinHeckeAlgebra`, and
   `nontrivial_polyEisenstein_and_subsingleton_split`.
3. **Concrete ground representations and sharpness counterexamples**:
   `dihedralCongruenceSubgroup`, `dihedralRibetRep_irreducible`, `dihedralRibetLattice`,
   `pythagoreanSubgroup`, `pythagoreanNaiveModThree_isDiagonal`,
   `exists_pythagoreanRibetLattice`, `reducibleDiagRep`,
   `not_isIrreducibleGL2_reducibleDiagRep`, `coboundary_of_conj_reducibleDiagRep`,
   `isEmpty_ribetLattice_reducibleDiagRep`, and `ramifiedInertia_not_le_ker_dihedral`.
-/

@[expose] public section

namespace Iwasawa.CuspidalCongruenceLattice

/-! ### 1. Ordinary Hecke–Eisenstein algebra splitting and constant-term divisibility -/

section EisensteinSplitting

/-- An ordinary Eisenstein–Hecke algebra splitting over a commutative base ring `Λ` consists of a
surjective cuspidal `Λ`-algebra projection `cuspProj : T →ₐ[Λ] Tcusp` and an Eisenstein
augmentation `eisAug : T →ₐ[Λ] Λ` whose kernels have trivial intersection. -/
structure EisensteinHeckeAlgebra (Λ T Tcusp : Type*) [CommRing Λ] [CommRing T] [CommRing Tcusp]
    [Algebra Λ T] [Algebra Λ Tcusp] where
  /-- Cuspidal restriction homomorphism `π_cusp : T →ₐ[Λ] Tcusp`. -/
  cuspProj : T →ₐ[Λ] Tcusp
  /-- Constant-term Eisenstein augmentation `ε_Eis : T →ₐ[Λ] Λ`. -/
  eisAug : T →ₐ[Λ] Λ
  /-- Surjectivity of the cuspidal restriction homomorphism. -/
  cuspProj_surjective : Function.Surjective cuspProj
  /-- Faithfulness of the joint cuspidal–Eisenstein splitting. -/
  ker_inf_eq_bot : RingHom.ker cuspProj.toRingHom ⊓ RingHom.ker eisAug.toRingHom = ⊥

namespace EisensteinHeckeAlgebra

variable {Λ T Tcusp : Type*} [CommRing Λ] [CommRing T] [CommRing Tcusp]
  [Algebra Λ T] [Algebra Λ Tcusp] (S : EisensteinHeckeAlgebra Λ T Tcusp)

/-- The cuspidal kernel `K_cusp = ker π_cusp ◁ T`. -/
def cuspidalKernel : Ideal T :=
  RingHom.ker S.cuspProj.toRingHom

/-- The Eisenstein ideal `I_Eis = ker ε_Eis ◁ T`. -/
def eisensteinIdeal : Ideal T :=
  RingHom.ker S.eisAug.toRingHom

/-- The cuspidal Eisenstein ideal `J_cusp = π_cusp(ker ε_Eis) ◁ Tcusp`. -/
def cuspidalEisensteinIdeal : Ideal Tcusp :=
  TauCeti.Iwasawa.congruenceIdeal S.cuspProj.toRingHom S.eisAug.toRingHom

/-- The Eisenstein congruence ideal `η_Eis = ε_Eis(ker π_cusp) ◁ Λ`. -/
def eisensteinCongruenceIdeal : Ideal Λ :=
  TauCeti.Iwasawa.congruenceIdealRight S.cuspProj.toRingHom S.eisAug.toRingHom

/-- Every Eisenstein augmentation `T →ₐ[Λ] Λ` is surjective, split by `algebraMap Λ T`. -/
theorem eisAug_surjective : Function.Surjective S.eisAug :=
  fun x ↦ ⟨algebraMap Λ T x, S.eisAug.commutes x⟩

/-- The diagonal ring homomorphism `(π_cusp, ε_Eis) : T →+* Tcusp × Λ` is injective. -/
theorem prod_injective :
    Function.Injective (RingHom.prod S.cuspProj.toRingHom S.eisAug.toRingHom) :=
  (TauCeti.Iwasawa.injective_prod_iff_ker_inf_ker_eq_bot
    S.cuspProj.toRingHom S.eisAug.toRingHom).mpr S.ker_inf_eq_bot

@[scoped simp]
theorem mem_cuspidalEisensteinIdeal_iff {x : Tcusp} :
    x ∈ S.cuspidalEisensteinIdeal ↔ ∃ t : T, S.eisAug t = 0 ∧ S.cuspProj t = x :=
  TauCeti.Iwasawa.mem_congruenceIdeal_of_surjective S.cuspProj_surjective

@[scoped simp]
theorem mem_eisensteinCongruenceIdeal_iff {y : Λ} :
    y ∈ S.eisensteinCongruenceIdeal ↔ ∃ t : T, S.cuspProj t = 0 ∧ S.eisAug t = y :=
  TauCeti.Iwasawa.mem_congruenceIdealRight_of_surjective S.eisAug_surjective

/-- Fundamental cuspidal–Eisenstein congruence isomorphism of `Λ`-algebras:
`(Tcusp ⧸ J_cusp) ≃ₐ[Λ] (Λ ⧸ η_Eis)`. -/
noncomputable def cuspidalCongruenceAlgEquiv :
    (Tcusp ⧸ S.cuspidalEisensteinIdeal) ≃ₐ[Λ] (Λ ⧸ S.eisensteinCongruenceIdeal) :=
  AlgEquiv.ofRingEquiv
    (f := TauCeti.Iwasawa.congruenceQuotientRingEquiv
      S.cuspProj.toRingHom S.eisAug.toRingHom S.cuspProj_surjective S.eisAug_surjective)
    (fun a ↦ by
      have h_cusp : algebraMap Λ Tcusp a = S.cuspProj (algebraMap Λ T a) :=
        (S.cuspProj.commutes a).symm
      have h_eis : a = S.eisAug (algebraMap Λ T a) :=
        (S.eisAug.commutes a).symm
      change TauCeti.Iwasawa.congruenceQuotientRingEquiv _ _ _ _
        (Ideal.Quotient.mk _ (algebraMap Λ Tcusp a)) =
        Ideal.Quotient.mk S.eisensteinCongruenceIdeal a
      rw [h_cusp]
      refine (TauCeti.Iwasawa.congruenceQuotientRingEquiv_mk
        S.cuspProj.toRingHom S.eisAug.toRingHom S.cuspProj_surjective
        S.eisAug_surjective (algebraMap Λ T a)).trans ?_
      exact congrArg (Ideal.Quotient.mk S.eisensteinCongruenceIdeal) h_eis.symm)

@[scoped simp]
theorem cuspidalCongruenceAlgEquiv_mk (t : T) :
    S.cuspidalCongruenceAlgEquiv (Ideal.Quotient.mk S.cuspidalEisensteinIdeal (S.cuspProj t)) =
      Ideal.Quotient.mk S.eisensteinCongruenceIdeal (S.eisAug t) :=
  TauCeti.Iwasawa.congruenceQuotientRingEquiv_mk
    S.cuspProj.toRingHom S.eisAug.toRingHom S.cuspProj_surjective S.eisAug_surjective t

/-- Canonical `Λ`-linear isomorphism `ker π_cusp ≃ₗ[Λ] η_Eis` induced by `ε_Eis`. -/
noncomputable def kerCuspidalLinearEquiv :
    S.cuspidalKernel ≃ₗ[Λ] S.eisensteinCongruenceIdeal :=
  TauCeti.Iwasawa.kerCongruenceIdealRightLinearEquiv
    S.cuspProj.toRingHom S.eisAug S.eisAug_surjective S.prod_injective

@[scoped simp]
theorem kerCuspidalLinearEquiv_apply (x : S.cuspidalKernel) :
    (S.kerCuspidalLinearEquiv x : Λ) = S.eisAug x.1 :=
  TauCeti.Iwasawa.kerCongruenceIdealRightLinearEquiv_apply
    S.cuspProj.toRingHom S.eisAug S.eisAug_surjective S.prod_injective x

/-- The cuspidal Eisenstein congruence quotient is nontrivial iff `η_Eis ≠ ⊤`. -/
theorem nontrivial_cuspidalQuotient_iff :
    Nontrivial (Tcusp ⧸ S.cuspidalEisensteinIdeal) ↔ S.eisensteinCongruenceIdeal ≠ ⊤ := by
  rw [← Ideal.Quotient.nontrivial_iff]
  exact S.cuspidalCongruenceAlgEquiv.toEquiv.nontrivial_congr

/-- Constant-term divisibility criterion on the cuspidal kernel: `η_Eis ≤ (Gχ)` holds when a
constant-term functional with a unit-normalized witness maps `K_cusp • m₀` into `(Gχ)`, and
conversely forces `Gχ ∣ c₀(k • m)` for every `k ∈ K_cusp` satisfying Eisenstein equivariance. -/
theorem eisensteinCongruenceIdeal_le_span_of_constantTerm {M : Type*} [AddCommGroup M]
    [Module Λ M] [Module T M] (c₀ : M →ₗ[Λ] Λ) (Gχ : Λ) :
    ((∃ m₀ : M, c₀ m₀ = 1 ∧
        (∀ k ∈ S.cuspidalKernel, c₀ (k • m₀) = S.eisAug k * c₀ m₀) ∧
        (∀ k ∈ S.cuspidalKernel, c₀ (k • m₀) ∈ Ideal.span {Gχ})) →
      S.eisensteinCongruenceIdeal ≤ Ideal.span {Gχ}) ∧
    (S.eisensteinCongruenceIdeal ≤ Ideal.span {Gχ} →
      ∀ k ∈ S.cuspidalKernel, ∀ m : M,
        c₀ (k • m) = S.eisAug k * c₀ m → Gχ ∣ c₀ (k • m)) := by
  refine ⟨fun ⟨m₀, hm₀, heq, hmem⟩ y hy ↦ ?_, fun hle k hk m hm ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := S.mem_eisensteinCongruenceIdeal_iff.mp hy
    have h_val : c₀ (k • m₀) = S.eisAug k := by
      rw [heq k hk, hm₀, mul_one]
    rw [← h_val]
    exact hmem k hk
  · have hy : S.eisAug k ∈ S.eisensteinCongruenceIdeal :=
      S.mem_eisensteinCongruenceIdeal_iff.mpr ⟨k, hk, rfl⟩
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hle hy)
    refine ⟨q * c₀ m, ?_⟩
    rw [hm, hq, mul_assoc]

/-- Normalized Eisenstein series cusp-congruence divisibility (Wiles 1990, Section 1.5): if `E` is
an Eisenstein eigenform with constant term `c₀(E) = Gχ` and leading Fourier coefficient `c₁(E) = 1`
while `K_cusp` annihilates `ker c₀`, subtracting `Gχ • m₀` yields a cusp form and forces
`η_Eis ≤ (Gχ)`. -/
theorem eisensteinCongruenceIdeal_le_span_of_eisensteinLift {M : Type*} [AddCommGroup M]
    [Module Λ M] [Module T M] [IsScalarTower Λ T M] (c₀ c₁ : M →ₗ[Λ] Λ)
    (h_ann : ∀ k ∈ S.cuspidalKernel, ∀ f : M, c₀ f = 0 → k • f = 0)
    {m₀ E : M} (hm₀ : c₀ m₀ = 1) (hE_eig : ∀ t : T, t • E = S.eisAug t • E)
    {Gχ : Λ} (hE_c₀ : c₀ E = Gχ) (hE_c₁ : c₁ E = 1) :
    c₀ (E - Gχ • m₀) = 0 ∧ S.eisensteinCongruenceIdeal ≤ Ideal.span {Gχ} := by
  have h_cusp : c₀ (E - Gχ • m₀) = 0 := by
    rw [map_sub, map_smul, hE_c₀, hm₀, smul_eq_mul, mul_one, sub_self]
  refine ⟨h_cusp, fun y hy ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := S.mem_eisensteinCongruenceIdeal_iff.mp hy
  have h_decomp : E = (E - Gχ • m₀) + Gχ • m₀ := (sub_add_cancel E (Gχ • m₀)).symm
  have hk_act : S.eisAug k • E = Gχ • (k • m₀) := by
    calc
      S.eisAug k • E = k • E := (hE_eig k).symm
      _ = k • ((E - Gχ • m₀) + Gχ • m₀) := by rw [← h_decomp]
      _ = k • (E - Gχ • m₀) + k • (Gχ • m₀) := smul_add k _ _
      _ = Gχ • (k • m₀) := by
        rw [h_ann k hk _ h_cusp, zero_add, ← algebraMap_smul T Gχ m₀,
          ← algebraMap_smul T Gχ (k • m₀), smul_comm k (algebraMap Λ T Gχ) m₀]
  have h_coeff := congrArg c₁ hk_act
  rw [map_smul, map_smul, hE_c₁, smul_eq_mul, mul_one, smul_eq_mul] at h_coeff
  exact Ideal.mem_span_singleton.mpr ⟨c₁ (k • m₀), h_coeff⟩

/-- Canonical surjective `Λ`-algebra homomorphism `Tcusp ⧸ J_cusp →ₐ[Λ] Λ ⧸ (η_Eis ⊔ (Gχ))`. -/
noncomputable def quotientToSubquotientAlgHom (Gχ : Λ) :
    (Tcusp ⧸ S.cuspidalEisensteinIdeal) →ₐ[Λ]
      (Λ ⧸ (S.eisensteinCongruenceIdeal ⊔ Ideal.span {Gχ})) :=
  (Ideal.Quotient.factorₐ Λ le_sup_left).comp S.cuspidalCongruenceAlgEquiv.toAlgHom

theorem quotientToSubquotientAlgHom_surjective (Gχ : Λ) :
    Function.Surjective (S.quotientToSubquotientAlgHom Gχ) :=
  (Ideal.Quotient.factor_surjective le_sup_left).comp S.cuspidalCongruenceAlgEquiv.surjective

/-- Canonical `Λ`-algebra surjection `Tcusp ⧸ J_cusp →ₐ[Λ] Λ ⧸ (Gχ)` when `η_Eis ≤ (Gχ)`. -/
noncomputable def quotientToSpanAlgHom {Gχ : Λ}
    (hle : S.eisensteinCongruenceIdeal ≤ Ideal.span {Gχ}) :
    (Tcusp ⧸ S.cuspidalEisensteinIdeal) →ₐ[Λ] (Λ ⧸ Ideal.span {Gχ}) :=
  (Ideal.Quotient.factorₐ Λ hle).comp S.cuspidalCongruenceAlgEquiv.toAlgHom

theorem quotientToSpanAlgHom_surjective {Gχ : Λ}
    (hle : S.eisensteinCongruenceIdeal ≤ Ideal.span {Gχ}) :
    Function.Surjective (S.quotientToSpanAlgHom hle) :=
  (Ideal.Quotient.factor_surjective hle).comp S.cuspidalCongruenceAlgEquiv.surjective

@[scoped simp]
theorem quotientToSpanAlgHom_mk {Gχ : Λ}
    (hle : S.eisensteinCongruenceIdeal ≤ Ideal.span {Gχ}) (t : T) :
    S.quotientToSpanAlgHom hle (Ideal.Quotient.mk S.cuspidalEisensteinIdeal (S.cuspProj t)) =
      Ideal.Quotient.mk (Ideal.span {Gχ}) (S.eisAug t) := by
  change Ideal.Quotient.factor hle
    (S.cuspidalCongruenceAlgEquiv (Ideal.Quotient.mk _ (S.cuspProj t))) = _
  rw [S.cuspidalCongruenceAlgEquiv_mk]
  rfl

/-- The natural factor map `Λ ⧸ (Gχ) →+* Λ ⧸ (η_Eis ⊔ (Gχ))` has trivial kernel iff
`η_Eis ≤ (Gχ)`. -/
theorem ker_subquotientFactor_eq_bot_iff (Gχ : Λ) :
    RingHom.ker (Ideal.Quotient.factor
      (le_sup_right : Ideal.span {Gχ} ≤ S.eisensteinCongruenceIdeal ⊔ Ideal.span {Gχ})) = ⊥ ↔
      S.eisensteinCongruenceIdeal ≤ Ideal.span {Gχ} := by
  refine ⟨fun hbot x hx ↦ ?_, fun hle ↦ ?_⟩
  · have h_mem_ker : Ideal.Quotient.mk (Ideal.span {Gχ}) x ∈
        RingHom.ker (Ideal.Quotient.factor
          (le_sup_right : Ideal.span {Gχ} ≤ S.eisensteinCongruenceIdeal ⊔ Ideal.span {Gχ})) := by
      rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_left hx
    rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at h_mem_ker
    exact h_mem_ker
  · rw [eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
      sup_eq_right.mpr hle] at hq
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact hq

end EisensteinHeckeAlgebra

/-! ### 2. Fiber-product congruence algebras and Kubota–Leopoldt Bernoulli instance -/

/-- The fiber-product `Λ`-subalgebra `{(x, y) ∈ Λ × Λ | G ∣ x - y}` of congruence depth `G`. -/
def congruenceFiberSubalgebra (Λ : Type*) [CommRing Λ] (G : Λ) : Subalgebra Λ (Λ × Λ) where
  carrier := {p : Λ × Λ | G ∣ p.1 - p.2}
  mul_mem' {a b} := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦
    ⟨u * b.1 + a.2 * v, by
      change a.1 * b.1 - a.2 * b.2 = G * (u * b.1 + a.2 * v)
      linear_combination b.1 * hu + a.2 * hv⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' {a b} := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦
    ⟨u + v, by
      change (a.1 + b.1) - (a.2 + b.2) = G * (u + v)
      linear_combination hu + hv⟩
  zero_mem' := ⟨0, by simp⟩
  algebraMap_mem' r := ⟨0, by simp⟩

@[scoped simp]
theorem mem_congruenceFiberSubalgebra_iff {Λ : Type*} [CommRing Λ] {G : Λ} {p : Λ × Λ} :
    p ∈ congruenceFiberSubalgebra Λ G ↔ G ∣ p.1 - p.2 :=
  Iff.rfl

/-- First-coordinate `Λ`-algebra projection on `congruenceFiberSubalgebra Λ G`. -/
def congruenceFiberFst (Λ : Type*) [CommRing Λ] (G : Λ) :
    congruenceFiberSubalgebra Λ G →ₐ[Λ] Λ :=
  (AlgHom.fst Λ Λ Λ).comp (congruenceFiberSubalgebra Λ G).val

/-- Second-coordinate `Λ`-algebra augmentation on `congruenceFiberSubalgebra Λ G`. -/
def congruenceFiberSnd (Λ : Type*) [CommRing Λ] (G : Λ) :
    congruenceFiberSubalgebra Λ G →ₐ[Λ] Λ :=
  (AlgHom.snd Λ Λ Λ).comp (congruenceFiberSubalgebra Λ G).val

/-- Canonical Eisenstein–Hecke algebra splitting on `congruenceFiberSubalgebra Λ G`. -/
def fiberEisensteinHeckeAlgebra (Λ : Type*) [CommRing Λ] (G : Λ) :
    EisensteinHeckeAlgebra Λ (congruenceFiberSubalgebra Λ G) Λ where
  cuspProj := congruenceFiberFst Λ G
  eisAug := congruenceFiberSnd Λ G
  cuspProj_surjective x := ⟨⟨(x, x), ⟨0, by simp⟩⟩, rfl⟩
  ker_inf_eq_bot := by
    rw [eq_bot_iff]
    rintro ⟨⟨x, y⟩, hxy⟩ ⟨hx, hy⟩
    change x = 0 at hx
    change y = 0 at hy
    subst hx hy
    rfl

/-- Both congruence ideals of `fiberEisensteinHeckeAlgebra Λ G` equal `Ideal.span {G}`. -/
theorem eisensteinCongruenceIdeal_fiber (Λ : Type*) [CommRing Λ] (G : Λ) :
    (fiberEisensteinHeckeAlgebra Λ G).eisensteinCongruenceIdeal = Ideal.span {G} ∧
      (fiberEisensteinHeckeAlgebra Λ G).cuspidalEisensteinIdeal = Ideal.span {G} := by
  refine ⟨?_, ?_⟩
  · ext y
    rw [EisensteinHeckeAlgebra.mem_eisensteinCongruenceIdeal_iff, Ideal.mem_span_singleton]
    refine ⟨fun ⟨⟨⟨a, b⟩, hab⟩, ha, hb⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · change a = 0 at ha
      change b = y at hb
      subst ha hb
      obtain ⟨q, hq⟩ := hab
      exact ⟨-q, by linear_combination -hq⟩
    · refine ⟨⟨(0, y), ⟨-q, ?_⟩⟩, rfl, rfl⟩
      change (0 : Λ) - y = G * (-q)
      linear_combination -hq
  · ext x
    rw [EisensteinHeckeAlgebra.mem_cuspidalEisensteinIdeal_iff, Ideal.mem_span_singleton]
    refine ⟨fun ⟨⟨⟨a, b⟩, hab⟩, hb, ha⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · change b = 0 at hb
      change a = x at ha
      subst ha hb
      rw [mem_congruenceFiberSubalgebra_iff] at hab
      simpa using hab
    · refine ⟨⟨(x, 0), ?_⟩, rfl, rfl⟩
      rw [mem_congruenceFiberSubalgebra_iff]
      exact ⟨q, by simpa using hq⟩

/-- For every odd prime `p`, Mazur's regularized Bernoulli series attached to `1 + p ∈ ℤ_[p]ˣ`
lies in the maximal ideal `(p, X)` of the Iwasawa algebra `ℤ_[p]⟦X⟧`. -/
theorem mazurBernoulliSeries_oneAddPUnit_mem_maximalIdeal (p : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) :
    AbstractMeasure.mazurBernoulliSeries (AbstractMeasure.oneAddPUnit p) ∈
      IsLocalRing.maximalIdeal (HidaFamily.IwasawaPowerSeries p) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
  intro h_unit
  have h_mul := congrArg PowerSeries.constantCoeff
    (AbstractMeasure.mazurBinomialQuotient_mul_mazurBernoulliSeries
      (AbstractMeasure.oneAddPUnit p))
  rw [map_mul, AbstractMeasure.constantCoeff_mazurBinomialQuotient,
    AbstractMeasure.constantCoeff_mazurBinomialRemainder, AbstractMeasure.val_oneAddPUnit] at h_mul
  have h_cast : (1 + (p : ℤ_[p])) = ((1 + p : ℕ) : ℤ_[p]) := by
    push_cast
    rfl
  rw [h_cast, Ring.choose_natCast] at h_mul
  have h_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  obtain ⟨k, hk⟩ : 2 ∣ 1 + p := ⟨(1 + p) / 2, by omega⟩
  have h_choose : Nat.choose (1 + p) 2 = p * k := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel_left, hk,
      Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_comm]
  rw [h_choose, Nat.cast_mul] at h_mul
  have h_unit_prod : IsUnit (((1 + p : ℕ) : ℤ_[p]) *
      PowerSeries.constantCoeff
        (AbstractMeasure.mazurBernoulliSeries (AbstractMeasure.oneAddPUnit p))) := by
    rw [← h_cast, ← AbstractMeasure.val_oneAddPUnit p]
    exact (AbstractMeasure.oneAddPUnit p).isUnit.mul h_unit
  rw [h_mul] at h_unit_prod
  have hp_unit : IsUnit (p : ℤ_[p]) := isUnit_of_mul_isUnit_left h_unit_prod
  have hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  exact (IsLocalRing.mem_maximalIdeal _).mp hp_mem hp_unit

/-- The Kubota–Leopoldt / Mazur–Bernoulli Eisenstein–Hecke algebra over `ℤ_[p]⟦X⟧`. -/
noncomputable def mazurBernoulliEisensteinAlgebra (p : ℕ) [Fact p.Prime] :
    EisensteinHeckeAlgebra (HidaFamily.IwasawaPowerSeries p)
      (congruenceFiberSubalgebra (HidaFamily.IwasawaPowerSeries p)
        (AbstractMeasure.mazurBernoulliSeries (AbstractMeasure.oneAddPUnit p)))
      (HidaFamily.IwasawaPowerSeries p) :=
  fiberEisensteinHeckeAlgebra (HidaFamily.IwasawaPowerSeries p)
    (AbstractMeasure.mazurBernoulliSeries (AbstractMeasure.oneAddPUnit p))

/-- For every odd prime `p`, the cuspidal Eisenstein congruence quotient of
`mazurBernoulliEisensteinAlgebra p` is nontrivial and its congruence ideal is generated by the
Amice transform of `mazurBernoulliMeasure (oneAddPUnit p)`. -/
theorem nontrivial_mazurBernoulliCuspidalQuotient (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Nontrivial (HidaFamily.IwasawaPowerSeries p ⧸
        (mazurBernoulliEisensteinAlgebra p).cuspidalEisensteinIdeal) ∧
      (mazurBernoulliEisensteinAlgebra p).eisensteinCongruenceIdeal =
        Ideal.span {(AbstractMeasure.mazurBernoulliMeasure
          (AbstractMeasure.oneAddPUnit p)).amiceTransform} := by
  have h_id := (eisensteinCongruenceIdeal_fiber (HidaFamily.IwasawaPowerSeries p)
    (AbstractMeasure.mazurBernoulliSeries (AbstractMeasure.oneAddPUnit p))).1
  refine ⟨?_, ?_⟩
  · rw [(mazurBernoulliEisensteinAlgebra p).nontrivial_cuspidalQuotient_iff]
    change (fiberEisensteinHeckeAlgebra _ _).eisensteinCongruenceIdeal ≠ ⊤
    rw [h_id]
    intro h_top
    have h_unit : IsUnit
        (AbstractMeasure.mazurBernoulliSeries (AbstractMeasure.oneAddPUnit p)) :=
      Ideal.span_singleton_eq_top.mp h_top
    exact (IsLocalRing.mem_maximalIdeal _).mp
      (mazurBernoulliSeries_oneAddPUnit_mem_maximalIdeal p hp2) h_unit
  · rw [AbstractMeasure.amiceTransform_mazurBernoulliMeasure]
    exact h_id

/-- Concrete polynomial Eisenstein–Hecke algebra over `ℤ[X]` along `X - C m`. -/
noncomputable def polyEisensteinHeckeAlgebra (m : ℤ) :
    EisensteinHeckeAlgebra (Polynomial ℤ)
      (congruenceFiberSubalgebra (Polynomial ℤ) (Polynomial.X - Polynomial.C m))
      (Polynomial ℤ) :=
  fiberEisensteinHeckeAlgebra (Polynomial ℤ) (Polynomial.X - Polynomial.C m)

/-- Over `ℤ[X]`, `polyEisensteinHeckeAlgebra m` has nontrivial congruence quotient, whereas the
split algebra `fiberEisensteinHeckeAlgebra (Polynomial ℤ) 1` has trivial congruence quotient. -/
theorem nontrivial_polyEisenstein_and_subsingleton_split (m : ℤ) :
    Nontrivial (Polynomial ℤ ⧸ (polyEisensteinHeckeAlgebra m).cuspidalEisensteinIdeal) ∧
      Subsingleton (Polynomial ℤ ⧸
        (fiberEisensteinHeckeAlgebra (Polynomial ℤ) 1).cuspidalEisensteinIdeal) := by
  refine ⟨?_, ?_⟩
  · rw [(polyEisensteinHeckeAlgebra m).nontrivial_cuspidalQuotient_iff]
    change (fiberEisensteinHeckeAlgebra (Polynomial ℤ)
      (Polynomial.X - Polynomial.C m)).eisensteinCongruenceIdeal ≠ ⊤
    rw [(eisensteinCongruenceIdeal_fiber (Polynomial ℤ) (Polynomial.X - Polynomial.C m)).1]
    intro h_top
    have h_unit : IsUnit (Polynomial.X - Polynomial.C m) :=
      Ideal.span_singleton_eq_top.mp h_top
    have h_eval : IsUnit (Polynomial.eval (m + 2) (Polynomial.X - Polynomial.C m)) :=
      h_unit.map (Polynomial.evalRingHom (m + 2))
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      add_sub_cancel_left] at h_eval
    have h_two : (2 : ℤ) = 1 ∨ (2 : ℤ) = -1 := Int.isUnit_iff.mp h_eval
    omega
  · rw [Ideal.Quotient.subsingleton_iff]
    rw [(eisensteinCongruenceIdeal_fiber (Polynomial ℤ) 1).2]
    exact Ideal.span_singleton_one

end EisensteinSplitting

/-! ### 3. Concrete classical ground producers and sharpness counterexamples -/

section GroundInstancesAndSharpness

/-- Standard involution `diag(1, -1)` in `GL₂(ℤ)`. -/
def invCGL : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := Matrix.diagonal ![1, -1]
  inv := Matrix.diagonal ![1, -1]
  val_inv := by
    rw [diag_mul_fin2]
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
  inv_val := by
    rw [diag_mul_fin2]
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp

private lemma mat2_reflection_sq {R : Type*} [CommRing R] (a b c d : R)
    (hd : d = -a) (h : a * a + b * c = 1) :
    mat2 a b c d * mat2 a b c d = 1 := by
  subst hd
  have h01 : (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by simp
  have h10 : (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by simp
  refine mat2_ext ?_ ?_ ?_ ?_
  · rw [mul_apply_fin2, Matrix.one_apply_eq]
    simpa using h
  · rw [mul_apply_fin2, h01]
    simp only [mat2_zero_zero, mat2_zero_one, mat2_one_one]
    ring
  · rw [mul_apply_fin2, h10]
    simp only [mat2_one_zero, mat2_zero_zero, mat2_one_one]
    ring
  · rw [mul_apply_fin2, Matrix.one_apply_eq]
    simp only [mat2_one_zero, mat2_zero_one, mat2_one_one]
    linear_combination h

private lemma mul_adj_mat2 {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A * mat2 (A 1 1) (-A 0 1) (-A 1 0) (A 0 0) = A.det • 1 := by
  have hdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have h01 : (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by simp
  have h10 : (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by simp
  refine mat2_ext ?_ ?_ ?_ ?_
  · rw [mul_apply_fin2]
    simp only [mat2_zero_zero, mat2_one_zero, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    linear_combination -hdet
  · rw [mul_apply_fin2]
    simp only [mat2_zero_one, mat2_one_one, Matrix.smul_apply, h01, smul_zero]
    ring
  · rw [mul_apply_fin2]
    simp only [mat2_zero_zero, mat2_one_zero, Matrix.smul_apply, h10, smul_zero]
    ring
  · rw [mul_apply_fin2]
    simp only [mat2_zero_one, mat2_one_one, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    linear_combination -hdet

private lemma inv_gl2_eq_det_inv_smul_adj {R : Type*} [CommRing R]
    (U : Matrix.GeneralLinearGroup (Fin 2) R) :
    U⁻¹.1 = U⁻¹.1.det • mat2 (U.1 1 1) (-U.1 0 1) (-U.1 1 0) (U.1 0 0) := by
  have h_det : U⁻¹.1.det * U.1.det = 1 := by
    rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  have h_mul : U.1 * (U⁻¹.1.det • mat2 (U.1 1 1) (-U.1 0 1) (-U.1 1 0) (U.1 0 0)) = 1 := by
    rw [Matrix.mul_smul, mul_adj_mat2, smul_smul, h_det, one_smul]
  calc
    U⁻¹.1 = U⁻¹.1 * (U.1 * (U⁻¹.1.det • mat2 (U.1 1 1) (-U.1 0 1) (-U.1 1 0) (U.1 0 0))) := by
      rw [h_mul, mul_one]
    _ = (U⁻¹.1 * U.1) * (U⁻¹.1.det • mat2 (U.1 1 1) (-U.1 0 1) (-U.1 1 0) (U.1 0 0)) := by
      rw [mul_assoc]
    _ = _ := by rw [Units.inv_mul, one_mul]

/-- Reflection `S_q = mat2 (1 + q) 1 (-q * (2 + q)) (-(1 + q))` of order `2` in `GL₂(ℤ)`. -/
def invSGL (q : ℤ) : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := mat2 (1 + q) 1 (-q * (2 + q)) (-(1 + q))
  inv := mat2 (1 + q) 1 (-q * (2 + q)) (-(1 + q))
  val_inv := by exact mat2_reflection_sq _ _ _ _ rfl (by ring)
  inv_val := by exact mat2_reflection_sq _ _ _ _ rfl (by ring)

/-- Concrete dihedral congruence subgroup `G_q = ⟨C, S_q⟩ ≤ GL₂(ℤ)`. -/
def dihedralCongruenceSubgroup (q : ℤ) : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ) :=
  Subgroup.closure {invCGL, invSGL q}

/-- Involution generator `c` inside `dihedralCongruenceSubgroup q`. -/
def dihedralInvC (q : ℤ) : dihedralCongruenceSubgroup q :=
  ⟨invCGL, Subgroup.subset_closure (Set.mem_insert _ _)⟩

/-- Second reflection generator `s_q` inside `dihedralCongruenceSubgroup q`. -/
def dihedralInvS (q : ℤ) : dihedralCongruenceSubgroup q :=
  ⟨invSGL q, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩

/-- Representation of `dihedralCongruenceSubgroup q` into `GL₂(R)` for any commutative ring `R`. -/
def dihedralRep (q : ℤ) (R : Type*) [CommRing R] :
    dihedralCongruenceSubgroup q →* Matrix.GeneralLinearGroup (Fin 2) R :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom R)).comp (dihedralCongruenceSubgroup q).subtype

/-- Determinant character of `dihedralCongruenceSubgroup q` into `Rˣ`. -/
def dihedralDetChar (q : ℤ) (R : Type*) [CommRing R] :
    dihedralCongruenceSubgroup q →* Rˣ :=
  (Units.map (Int.castRingHom R).toMonoidHom).comp
    (Matrix.GeneralLinearGroup.det.comp (dihedralCongruenceSubgroup q).subtype)

private lemma dihedralCongruenceSubgroup_mod (q : ℤ)
    (g : dihedralCongruenceSubgroup q) :
    q ∣ g.1.1 0 0 - 1 ∧ q ∣ g.1.1 1 0 ∧ q ∣ g.1.1 1 1 - g.1.1.det := by
  refine Subgroup.closure_induction
    (p := fun x _ ↦ q ∣ x.1 0 0 - 1 ∧ q ∣ x.1 1 0 ∧ q ∣ x.1 1 1 - x.1.det) ?_ ?_ ?_ ?_ g.2
  · rintro x (rfl | rfl)
    · refine ⟨⟨0, by simp [invCGL]⟩, ⟨0, by simp [invCGL]⟩, ⟨0, ?_⟩⟩
      simp [invCGL]
    · refine ⟨⟨1, by simp [invSGL]⟩, ⟨-(2 + q), ?_⟩, ⟨-1, ?_⟩⟩
      · simp only [invSGL, mat2_one_zero]
        ring
      · have hdet : (invSGL q).1.det = -1 := by
          rw [Matrix.det_fin_two]
          simp only [invSGL, mat2_zero_zero, mat2_one_one, mat2_zero_one, mat2_one_zero]
          ring
        rw [hdet]
        simp only [invSGL, mat2_one_one]
        ring
  · exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  · rintro x y _ _ ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩, ⟨w₁, hw₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩, ⟨w₂, hw₂⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨u₁ * y.1 0 0 + u₂ + x.1 0 1 * v₂, ?_⟩
      change (x.1 * y.1) 0 0 - 1 = _
      rw [mul_apply_fin2]
      linear_combination y.1 0 0 * hu₁ + hu₂ + x.1 0 1 * hv₂
    · refine ⟨v₁ * y.1 0 0 + x.1 1 1 * v₂, ?_⟩
      change (x.1 * y.1) 1 0 = _
      rw [mul_apply_fin2]
      linear_combination y.1 0 0 * hv₁ + x.1 1 1 * hv₂
    · refine ⟨v₁ * y.1 0 1 + w₁ * y.1 1 1 + x.1.det * w₂, ?_⟩
      change (x.1 * y.1) 1 1 - (x.1 * y.1).det = _
      rw [Matrix.det_mul, mul_apply_fin2]
      linear_combination y.1 0 1 * hv₁ + y.1 1 1 * hw₁ + x.1.det * hw₂
  · rintro x _ ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩
    have h_det : x⁻¹.1.det * x.1.det = 1 := by
      rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
    have h_adj := inv_gl2_eq_det_inv_smul_adj x
    have h00 : x⁻¹.1 0 0 = x⁻¹.1.det * x.1 1 1 := by
      simpa using congrArg (fun M ↦ M 0 0) h_adj
    have h10 : x⁻¹.1 1 0 = x⁻¹.1.det * (-x.1 1 0) := by
      simpa using congrArg (fun M ↦ M 1 0) h_adj
    have h11 : x⁻¹.1 1 1 = x⁻¹.1.det * x.1 0 0 := by
      simpa using congrArg (fun M ↦ M 1 1) h_adj
    refine ⟨⟨x⁻¹.1.det * w, ?_⟩, ⟨-x⁻¹.1.det * v, ?_⟩, ⟨x⁻¹.1.det * u, ?_⟩⟩
    · rw [h00]
      linear_combination x⁻¹.1.det * hw + h_det
    · rw [h10]
      linear_combination -x⁻¹.1.det * hv
    · rw [h11]
      linear_combination x⁻¹.1.det * hu

/-- Over any characteristic-zero field `K` and integer `q ≥ 1`, `dihedralRep q K` is irreducible. -/
theorem dihedralRibetRep_irreducible {q : ℤ} (hq : 1 ≤ q) (K : Type*) [Field K] [CharZero K] :
    IsIrreducibleGL2 (dihedralRep q K) := by
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  have hc : (dihedralRep q K (dihedralInvC q)).1 = Matrix.diagonal ![1, -1] := by
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp [dihedralRep, dihedralInvC, invCGL]
    · simp [dihedralRep, dihedralInvC, invCGL]
    · simp [dihedralRep, dihedralInvC, invCGL]
    · simp [dihedralRep, dihedralInvC, invCGL]
  rw [isIrreducibleGL2_iff_offDiag_of_diag_involution h2K hc]
  refine ⟨⟨dihedralInvS q, ?_⟩, ⟨dihedralInvS q, ?_⟩⟩
  · change ((invSGL q).1 0 1 : K) ≠ 0
    simp [invSGL]
  · change ((invSGL q).1 1 0 : K) ≠ 0
    simp only [invSGL, mat2_one_zero]
    have h_nz : -q * (2 + q) ≠ 0 := by nlinarith
    exact Int.cast_ne_zero.mpr h_nz

/-- Explicit `RibetLattice` for `dihedralRep (p^r) ℚ_[p]` over `ℤ_[p]` of congruence depth `r`. -/
noncomputable def dihedralRibetLattice (p r : ℕ) [Fact p.Prime] :
    RibetLattice ℤ_[p] (dihedralRep ((p : ℤ) ^ r) ℚ_[p])
      (dihedralDetChar ((p : ℤ) ^ r) ℤ_[p]) (dihedralInvC ((p : ℤ) ^ r)) (p : ℤ_[p]) r where
  θ := 1
  intRep := dihedralRep ((p : ℤ) ^ r) ℤ_[p]
  conj_eq g := by
    rw [inv_one, Units.val_one, diag_mul_fin2, mul_diag_fin2]
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp [dihedralRep]
    · simp [dihedralRep]
    · simp [dihedralRep]
    · simp [dihedralRep]
  intRep_c := by
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp [dihedralRep, dihedralInvC, invCGL]
    · simp [dihedralRep, dihedralInvC, invCGL]
    · simp [dihedralRep, dihedralInvC, invCGL]
    · simp [dihedralRep, dihedralInvC, invCGL]
  diag_zero_congr g := by
    obtain ⟨⟨u, hu⟩, _, _⟩ := dihedralCongruenceSubgroup_mod ((p : ℤ) ^ r) g
    rw [Ideal.mem_span_singleton]
    refine ⟨(u : ℤ_[p]), ?_⟩
    change ((g.1.1 0 0 : ℤ_[p]) - 1) = (p : ℤ_[p]) ^ r * (u : ℤ_[p])
    exact_mod_cast hu
  diag_one_congr g := by
    obtain ⟨_, _, ⟨w, hw⟩⟩ := dihedralCongruenceSubgroup_mod ((p : ℤ) ^ r) g
    rw [Ideal.mem_span_singleton]
    refine ⟨(w : ℤ_[p]), ?_⟩
    change (g.1.1 1 1 : ℤ_[p]) - (g.1.1.det : ℤ_[p]) = (p : ℤ_[p]) ^ r * (w : ℤ_[p])
    exact_mod_cast hw
  lower_left_mem g := by
    obtain ⟨_, ⟨v, hv⟩, _⟩ := dihedralCongruenceSubgroup_mod ((p : ℤ) ^ r) g
    rw [Ideal.mem_span_singleton]
    refine ⟨(v : ℤ_[p]), ?_⟩
    change (g.1.1 1 0 : ℤ_[p]) = (p : ℤ_[p]) ^ r * (v : ℤ_[p])
    exact_mod_cast hv
  exists_upper_right_unit := ⟨dihedralInvS ((p : ℤ) ^ r), by
    change IsUnit (((invSGL ((p : ℤ) ^ r)).1 0 1 : ℤ) : ℤ_[p])
    simp [invSGL]⟩

/-- Unit `5 ∈ ℤ_[3]ˣ` used in the Pythagorean `(3, 4, 5)` reflection over `ℤ_[3]`. -/
noncomputable def fiveUnitThree : ℤ_[3]ˣ :=
  have h_not_dvd : ¬ (3 : ℤ_[3]) ∣ (5 : ℤ_[3]) := by
    intro h_dvd
    obtain ⟨k, hk⟩ := h_dvd
    have hk_mod : PadicInt.toZMod (5 : ℤ_[3]) =
        PadicInt.toZMod (3 : ℤ_[3]) * PadicInt.toZMod k := by
      rw [← map_mul, ← hk]
    have h3 : PadicInt.toZMod (3 : ℤ_[3]) = (3 : ZMod 3) := map_ofNat _ 3
    have h5 : PadicInt.toZMod (5 : ℤ_[3]) = (5 : ZMod 3) := map_ofNat _ 5
    rw [h3, h5] at hk_mod
    have h5_zero : (5 : ZMod 3) = 0 := by
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30, zero_mul] at hk_mod
      exact hk_mod
    exact (by decide : (5 : ZMod 3) ≠ 0) h5_zero
  (not_not.mp (mt PadicInt.not_isUnit_iff_dvd.mp h_not_dvd)).unit

private lemma val_fiveUnitThree : ((fiveUnitThree : ℤ_[3]ˣ) : ℤ_[3]) = 5 :=
  IsUnit.unit_spec _

/-- Pythagorean reflection `P_{3,4,5} = mat2 (-4/5) (3/5) (3/5) (4/5) ∈ GL₂(ℤ_[3])`. -/
noncomputable def pythagoreanReflGL : Matrix.GeneralLinearGroup (Fin 2) ℤ_[3] :=
  let u5 : ℤ_[3] := ((fiveUnitThree⁻¹ : ℤ_[3]ˣ) : ℤ_[3])
  have hu5 : (5 : ℤ_[3]) * u5 = 1 := by
    rw [← val_fiveUnitThree]
    exact Units.mul_inv fiveUnitThree
  let P : Matrix (Fin 2) (Fin 2) ℤ_[3] := mat2 (-4 * u5) (3 * u5) (3 * u5) (4 * u5)
  have hP_sq : P * P = 1 := by
    exact mat2_reflection_sq (-4 * u5) (3 * u5) (3 * u5) (4 * u5) (by ring)
      (by linear_combination (5 * u5 + 1) * hu5)
  { val := P
    inv := P
    val_inv := hP_sq
    inv_val := hP_sq }

/-- Concrete Pythagorean subgroup `G_{3,4,5} ≤ GL₂(ℤ_[3])` generated by `diag(1, -1)` and
`pythagoreanReflGL`. -/
noncomputable def pythagoreanSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[3]) :=
  Subgroup.closure
    {Matrix.GeneralLinearGroup.map (Int.castRingHom ℤ_[3]) invCGL, pythagoreanReflGL}

/-- In the naive lattice `ℤ_[3]^2`, `pythagoreanReflGL` reduces modulo `3` to the split diagonal
matrix `diag(1, -1)`. -/
theorem pythagoreanNaiveModThree_isDiagonal :
    pythagoreanReflGL.1.map (PadicInt.toZMod (p := 3)) = Matrix.diagonal ![1, -1] := by
  have hu5 : (5 : ℤ_[3]) * ((fiveUnitThree⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) = 1 := by
    rw [← val_fiveUnitThree]
    exact Units.mul_inv fiveUnitThree
  have hu5_mod : PadicInt.toZMod (((fiveUnitThree⁻¹ : ℤ_[3]ˣ) : ℤ_[3])) = (2 : ZMod 3) := by
    have h_map := congrArg (PadicInt.toZMod (p := 3)) hu5
    rw [map_mul, map_one] at h_map
    have h5 : PadicInt.toZMod (5 : ℤ_[3]) = (2 : ZMod 3) := by
      rw [map_ofNat]
      decide
    rw [h5] at h_map
    have h_mul2 := congrArg ((2 : ZMod 3) * ·) h_map
    have h4 : (2 : ZMod 3) * (2 * PadicInt.toZMod (((fiveUnitThree⁻¹ : ℤ_[3]ˣ) : ℤ_[3]))) =
        PadicInt.toZMod (((fiveUnitThree⁻¹ : ℤ_[3]ˣ) : ℤ_[3])) := by
      rw [← mul_assoc]
      have h22 : (2 : ZMod 3) * 2 = 1 := by decide
      rw [h22, one_mul]
    rw [h4, mul_one] at h_mul2
    exact h_mul2
  have hd01 : (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1 = 0 := by simp
  have hd10 : (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1 0 = 0 := by simp
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [pythagoreanReflGL, Matrix.map_apply, mat2_zero_zero, map_mul, map_neg,
      map_ofNat, hu5_mod, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    decide
  · rw [hd01]
    simp only [pythagoreanReflGL, Matrix.map_apply, mat2_zero_one, map_mul, map_ofNat, hu5_mod]
    decide
  · rw [hd10]
    simp only [pythagoreanReflGL, Matrix.map_apply, mat2_one_zero, map_mul, map_ofNat, hu5_mod]
    decide
  · simp only [pythagoreanReflGL, Matrix.map_apply, mat2_one_one, map_mul, map_ofNat,
      hu5_mod, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
    decide

/-- Despite having split naive mod-`3` reduction, the Pythagorean `(3, 4, 5)` representation over
`ℚ_[3]` is irreducible and admits a depth-`2` (modulo `9`) Ribet lattice via
`exists_ribetLattice`. -/
theorem exists_pythagoreanRibetLattice :
    let ρ : pythagoreanSubgroup →* Matrix.GeneralLinearGroup (Fin 2) ℚ_[3] :=
      (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[3] ℚ_[3])).comp pythagoreanSubgroup.subtype
    let χ : pythagoreanSubgroup →* ℤ_[3]ˣ :=
      Matrix.GeneralLinearGroup.det.comp pythagoreanSubgroup.subtype
    let c : pythagoreanSubgroup :=
      ⟨Matrix.GeneralLinearGroup.map (Int.castRingHom ℤ_[3]) invCGL,
        Subgroup.subset_closure (Set.mem_insert _ _)⟩
    IsIrreducibleGL2 ρ ∧ Nonempty (RibetLattice ℤ_[3] ρ χ c (3 : ℤ_[3]) 2) := by
  intro ρ χ c
  have h2_not_dvd : ¬ (3 : ℤ_[3]) ∣ (2 : ℤ_[3]) := by
    intro h_dvd
    obtain ⟨k, hk⟩ := h_dvd
    have hk_mod : PadicInt.toZMod (2 : ℤ_[3]) =
        PadicInt.toZMod (3 : ℤ_[3]) * PadicInt.toZMod k := by
      rw [← map_mul, ← hk]
    have h3 : PadicInt.toZMod (3 : ℤ_[3]) = (0 : ZMod 3) := by
      rw [map_ofNat]
      decide
    have h2 : PadicInt.toZMod (2 : ℤ_[3]) = (2 : ZMod 3) := map_ofNat _ 2
    rw [h3, h2, zero_mul] at hk_mod
    exact (by decide : (2 : ZMod 3) ≠ 0) hk_mod
  have h2_unit : IsUnit (2 : ℤ_[3]) :=
    not_not.mp (mt PadicInt.not_isUnit_iff_dvd.mp h2_not_dvd)
  have hc_mat : (ρ c).1 = Matrix.diagonal ![1, -1] := by
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp [ρ, c, invCGL]
    · simp [ρ, c, invCGL]
    · simp [ρ, c, invCGL]
    · simp [ρ, c, invCGL]
  have hu5 : (5 : ℤ_[3]) * ((fiveUnitThree⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) = 1 := by
    rw [← val_fiveUnitThree]
    exact Units.mul_inv fiveUnitThree
  let p_elem : pythagoreanSubgroup :=
    ⟨pythagoreanReflGL, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩
  have h_irr : IsIrreducibleGL2 ρ := by
    rw [isIrreducibleGL2_iff_offDiag_of_diag_involution (two_ne_zero : (2 : ℚ_[3]) ≠ 0) hc_mat]
    have h35_nz : algebraMap ℤ_[3] ℚ_[3] (3 * ((fiveUnitThree⁻¹ : ℤ_[3]ˣ) : ℤ_[3])) ≠ 0 := by
      rw [map_mul, map_ofNat]
      exact mul_ne_zero (by norm_num)
        (((fiveUnitThree⁻¹).isUnit.map (algebraMap ℤ_[3] ℚ_[3])).ne_zero)
    exact ⟨⟨p_elem, h35_nz⟩, ⟨p_elem, h35_nz⟩⟩
  have h_mod9 : ∀ g : pythagoreanSubgroup,
      (3 : ℤ_[3]) ^ 2 ∣ g.1.1 0 0 - 1 ∧ (3 : ℤ_[3]) ^ 2 ∣ g.1.1 1 1 - g.1.1.det ∧
        (3 : ℤ_[3]) ∣ g.1.1 0 1 ∧ (3 : ℤ_[3]) ∣ g.1.1 1 0 := by
    intro g
    refine Subgroup.closure_induction
      (p := fun x _ ↦ (3 : ℤ_[3]) ^ 2 ∣ x.1 0 0 - 1 ∧ (3 : ℤ_[3]) ^ 2 ∣ x.1 1 1 - x.1.det ∧
        (3 : ℤ_[3]) ∣ x.1 0 1 ∧ (3 : ℤ_[3]) ∣ x.1 1 0) ?_ ?_ ?_ ?_ g.2
    · rintro x (rfl | rfl)
      · refine ⟨⟨0, by simp [invCGL]⟩, ⟨0, ?_⟩, ⟨0, by simp [invCGL]⟩, ⟨0, by simp [invCGL]⟩⟩
        simp [invCGL]
      · have hdet_p : pythagoreanReflGL.1.det = -1 := by
          rw [Matrix.det_fin_two]
          simp only [pythagoreanReflGL, mat2_zero_zero, mat2_one_one, mat2_zero_one, mat2_one_zero]
          linear_combination -(5 * ((fiveUnitThree⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) + 1) * hu5
        refine ⟨⟨-((fiveUnitThree⁻¹ : ℤ_[3]ˣ) : ℤ_[3]), ?_⟩,
          ⟨((fiveUnitThree⁻¹ : ℤ_[3]ˣ) : ℤ_[3]), ?_⟩,
          ⟨((fiveUnitThree⁻¹ : ℤ_[3]ˣ) : ℤ_[3]), rfl⟩,
          ⟨((fiveUnitThree⁻¹ : ℤ_[3]ˣ) : ℤ_[3]), rfl⟩⟩
        · simp only [pythagoreanReflGL, mat2_zero_zero]
          linear_combination hu5
        · rw [hdet_p]
          simp only [pythagoreanReflGL, mat2_one_one]
          linear_combination -hu5
    · exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
    · rintro x y _ _ ⟨⟨u₁, hu₁⟩, ⟨w₁, hw₁⟩, ⟨b₁, hb₁⟩, ⟨c₁, hc₁⟩⟩
        ⟨⟨u₂, hu₂⟩, ⟨w₂, hw₂⟩, ⟨b₂, hb₂⟩, ⟨c₂, hc₂⟩⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine ⟨u₁ * y.1 0 0 + u₂ + b₁ * c₂, ?_⟩
        change (x.1 * y.1) 0 0 - 1 = _
        rw [mul_apply_fin2, hb₁, hc₂]
        linear_combination y.1 0 0 * hu₁ + hu₂
      · refine ⟨c₁ * b₂ + w₁ * y.1 1 1 + x.1.det * w₂, ?_⟩
        change (x.1 * y.1) 1 1 - (x.1 * y.1).det = _
        rw [Matrix.det_mul, mul_apply_fin2, hc₁, hb₂]
        linear_combination y.1 1 1 * hw₁ + x.1.det * hw₂
      · refine ⟨x.1 0 0 * b₂ + b₁ * y.1 1 1, ?_⟩
        change (x.1 * y.1) 0 1 = _
        rw [mul_apply_fin2, hb₁, hb₂]
        ring
      · refine ⟨c₁ * y.1 0 0 + x.1 1 1 * c₂, ?_⟩
        change (x.1 * y.1) 1 0 = _
        rw [mul_apply_fin2, hc₁, hc₂]
        ring
    · rintro x _ ⟨⟨u, hu⟩, ⟨w, hw⟩, ⟨b, hb⟩, ⟨c₀, hc₀⟩⟩
      have h_det_mul : x⁻¹.1.det * x.1.det = 1 := by
        rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
      have h_adj := inv_gl2_eq_det_inv_smul_adj x
      have h00 : x⁻¹.1 0 0 = x⁻¹.1.det * x.1 1 1 := by
        simpa using congrArg (fun M ↦ M 0 0) h_adj
      have h01 : x⁻¹.1 0 1 = x⁻¹.1.det * (-x.1 0 1) := by
        simpa using congrArg (fun M ↦ M 0 1) h_adj
      have h10 : x⁻¹.1 1 0 = x⁻¹.1.det * (-x.1 1 0) := by
        simpa using congrArg (fun M ↦ M 1 0) h_adj
      have h11 : x⁻¹.1 1 1 = x⁻¹.1.det * x.1 0 0 := by
        simpa using congrArg (fun M ↦ M 1 1) h_adj
      refine ⟨⟨x⁻¹.1.det * w, ?_⟩, ⟨x⁻¹.1.det * u, ?_⟩,
        ⟨-x⁻¹.1.det * b, ?_⟩, ⟨-x⁻¹.1.det * c₀, ?_⟩⟩
      · rw [h00]
        linear_combination x⁻¹.1.det * hw + h_det_mul
      · rw [h11]
        linear_combination x⁻¹.1.det * hu
      · rw [h01, hb]
        ring
      · rw [h10, hc₀]
        ring
  have h3_irr : Irreducible (3 : ℤ_[3]) :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal (3 : ℤ_[3])
      (by norm_num) PadicInt.maximalIdeal_eq_span_p
  have hc_odd : (χ c : ℤ_[3]) = -1 := by
    change ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℤ_[3]) invCGL).1.det : ℤ_[3]) = -1
    simp [invCGL]
  refine ⟨h_irr, exists_ribetLattice h2_unit h3_irr 2 ρ h_irr χ hc_mat hc_odd
    (trR := fun g ↦ Matrix.trace g.1.1)
    (fun g ↦ by simp [ρ, trace_fin2])
    (fun g ↦ ?_)⟩
  obtain ⟨⟨u, hu⟩, ⟨w, hw⟩, _, _⟩ := h_mod9 g
  rw [Ideal.mem_span_singleton]
  refine ⟨u + w, ?_⟩
  rw [trace_fin2]
  change (g.1.1 0 0 + g.1.1 1 1) - (1 + g.1.1.det) = (3 : ℤ_[3]) ^ 2 * (u + w)
  linear_combination hu + hw

/-- Concrete depth-`2` Ribet lattice over `ℤ_[3]` for the Pythagorean `(3, 4, 5)` subgroup
`pythagoreanSubgroup`, extracted from `exists_pythagoreanRibetLattice`. -/
noncomputable def pythagoreanRibetLattice :
    RibetLattice ℤ_[3]
      ((Matrix.GeneralLinearGroup.map (algebraMap ℤ_[3] ℚ_[3])).comp pythagoreanSubgroup.subtype)
      (Matrix.GeneralLinearGroup.det.comp pythagoreanSubgroup.subtype)
      ⟨Matrix.GeneralLinearGroup.map (Int.castRingHom ℤ_[3]) invCGL,
        Subgroup.subset_closure (Set.mem_insert _ _)⟩
      (3 : ℤ_[3]) 2 :=
  Classical.choice exists_pythagoreanRibetLattice.2

/-- Reducible diagonal representation `ρ_red(g) = diag(1, χ(g))` over `K`. -/
def reducibleDiagRep {R K G : Type*} [CommRing R] [Field K] [Algebra R K] [Group G]
    (χ : G →* Rˣ) : G →* Matrix.GeneralLinearGroup (Fin 2) K where
  toFun g :=
    { val := Matrix.diagonal ![1, algebraMap R K (χ g : R)]
      inv := Matrix.diagonal ![1, algebraMap R K (((χ g)⁻¹ : Rˣ) : R)]
      val_inv := by
        rw [diag_mul_fin2]
        refine mat2_ext ?_ ?_ ?_ ?_
        · simp
        · simp
        · simp
        · simp only [mat2_one_one, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
            Matrix.cons_val_zero, Matrix.one_apply_eq]
          rw [← map_mul, Units.mul_inv, map_one]
      inv_val := by
        rw [diag_mul_fin2]
        refine mat2_ext ?_ ?_ ?_ ?_
        · simp
        · simp
        · simp
        · simp only [mat2_one_one, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
            Matrix.cons_val_zero, Matrix.one_apply_eq]
          rw [← map_mul, Units.inv_mul, map_one] }
  map_one' := by
    apply Units.ext
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
  map_mul' g h := by
    apply Units.ext
    rw [Units.val_mul, diag_mul_fin2]
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp

/-- Exact Eisenstein trace identity `tr(ρ_red(g)) = 1 + χ(g)` for `reducibleDiagRep χ`. -/
@[scoped simp]
theorem trace_reducibleDiagRep {R K G : Type*} [CommRing R] [Field K] [Algebra R K] [Group G]
    (χ : G →* Rˣ) (g : G) :
    Matrix.trace (reducibleDiagRep (K := K) χ g).1 = algebraMap R K (1 + (χ g : R)) := by
  simp [reducibleDiagRep]

/-- Sharpness 1a: `reducibleDiagRep χ` is never irreducible over `K`. -/
theorem not_isIrreducibleGL2_reducibleDiagRep {R K G : Type*} [CommRing R] [Field K]
    [Algebra R K] [Group G] (χ : G →* Rˣ) :
    ¬ IsIrreducibleGL2 (reducibleDiagRep (K := K) χ) := by
  intro h_irr
  let e₀ : Fin 2 → K := ![1, 0]
  let W₀ : Submodule K (Fin 2 → K) := Submodule.span K {e₀}
  have h_inv : ∀ g : G, ∀ w ∈ W₀, (reducibleDiagRep (K := K) χ g).1.mulVec w ∈ W₀ := by
    intro g w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [Matrix.mulVec_smul]
    have h_fix : (reducibleDiagRep (K := K) χ g).1.mulVec e₀ = e₀ := by
      ext i
      fin_cases i
      · simp [reducibleDiagRep, e₀, mulVec_apply_fin2]
      · simp [reducibleDiagRep, e₀, mulVec_apply_fin2]
    rw [h_fix]
    exact Submodule.smul_mem W₀ a (Submodule.subset_span rfl)
  rcases h_irr W₀ h_inv with h_bot | h_top
  · have he₀ : e₀ ∈ W₀ := Submodule.subset_span rfl
    rw [h_bot, Submodule.mem_bot] at he₀
    exact one_ne_zero (congrFun he₀ 0)
  · have he₁ : (![0, 1] : Fin 2 → K) ∈ W₀ := by
      rw [h_top]
      exact Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he₁
    have ha1 := congrFun ha 1
    simp [e₀] at ha1

/-- Sharpness 1b: for *every* `P ∈ GL₂(K)` conjugating `reducibleDiagRep χ` into `M₂(R)`, the
mod-`ϖ^r` `(0,1)`-entry is a coboundary `u * (χ̄_r(g) - 1)` vanishing on `charKer χ ϖ r`. -/
theorem coboundary_of_conj_reducibleDiagRep {R K G : Type*} [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group G]
    (h2 : IsUnit (2 : R)) {χ : G →* Rˣ} {c : G} (hc_odd : (χ c : R) = -1) (ϖ : R) (r : ℕ)
    (P : Matrix.GeneralLinearGroup (Fin 2) K) (MR : G → Matrix (Fin 2) (Fin 2) R)
    (h_conj : ∀ g : G, (MR g).map (algebraMap R K) =
      P⁻¹.1 * (reducibleDiagRep (K := K) χ g).1 * P.1) :
    ∃ u : R ⧸ Ideal.span {ϖ ^ r},
      ∀ g : G, Ideal.Quotient.mk (Ideal.span {ϖ ^ r}) (MR g 0 1) =
        u * ((resChar χ ϖ r g : R ⧸ Ideal.span {ϖ ^ r}) - 1) := by
  have hdet_ne : P.1.det ≠ 0 := (det_isUnit_gl2 P).ne_zero
  have hP_det_inv : P⁻¹.1.det = P.1.det⁻¹ := by
    have h_prod : P⁻¹.1.det * P.1.det = 1 := by
      rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
    exact mul_right_cancel₀ hdet_ne (h_prod.trans (inv_mul_cancel₀ hdet_ne).symm)
  have hP_inv : P⁻¹.1 = P.1.det⁻¹ • mat2 (P.1 1 1) (-P.1 0 1) (-P.1 1 0) (P.1 0 0) := by
    rw [inv_gl2_eq_det_inv_smul_adj P, hP_det_inv]
  have h01_formula : ∀ g : G, algebraMap R K (MR g 0 1) =
      -(P.1.det⁻¹ * P.1 0 1 * P.1 1 1) * (algebraMap R K (χ g : R) - 1) := by
    intro g
    have hg := congrArg (fun M ↦ M 0 1) (h_conj g)
    change algebraMap R K (MR g 0 1) =
      (P⁻¹.1 * Matrix.diagonal ![1, algebraMap R K (χ g : R)] * P.1) 0 1 at hg
    rw [mul_diag_fin2, mul_apply_fin2, hP_inv] at hg
    simp only [mat2_zero_zero, mat2_zero_one, Matrix.smul_apply, smul_eq_mul] at hg
    rw [hg]
    ring
  let inv2 : R := (h2.unit⁻¹ : Rˣ)
  let lam : R := inv2 * MR c 0 1
  have h_lam_K : algebraMap R K lam = P.1.det⁻¹ * P.1 0 1 * P.1 1 1 := by
    have hc := h01_formula c
    rw [hc_odd, map_neg, map_one] at hc
    have hc2 : algebraMap R K (MR c 0 1) = 2 * (P.1.det⁻¹ * P.1 0 1 * P.1 1 1) := by
      linear_combination hc
    dsimp only [lam]
    rw [map_mul, hc2, ← mul_assoc, ← map_ofNat (algebraMap R K) 2, ← map_mul,
      h2.val_inv_mul, map_one, one_mul]
  refine ⟨Ideal.Quotient.mk (Ideal.span {ϖ ^ r}) (-lam), fun g ↦ ?_⟩
  have h_eq_R : MR g 0 1 = (-lam) * ((χ g : R) - 1) := by
    apply IsFractionRing.injective R K
    rw [h01_formula g, map_mul, map_neg, map_sub, map_one, h_lam_K]
  rw [h_eq_R, map_mul, map_sub, map_one, coe_resChar]

/-- Sharpness 1c: `reducibleDiagRep χ` admits no `RibetLattice` for `r ≥ 1`. -/
theorem isEmpty_ribetLattice_reducibleDiagRep {R K G : Type*} [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group G]
    (h2 : IsUnit (2 : R)) {ϖ : R} (hϖ : Irreducible ϖ) {r : ℕ} (hr : 1 ≤ r)
    {χ : G →* Rˣ} {c : G} (hc_odd : (χ c : R) = -1) :
    IsEmpty (RibetLattice R (reducibleDiagRep (K := K) χ) χ c ϖ r) := by
  refine ⟨fun L ↦ ?_⟩
  let P : Matrix.GeneralLinearGroup (Fin 2) K :=
    { val := Matrix.diagonal ![(L.θ : K), 1]
      inv := Matrix.diagonal ![((L.θ⁻¹ : Kˣ) : K), 1]
      val_inv := by
        rw [diag_mul_fin2]
        refine mat2_ext ?_ ?_ ?_ ?_
        · simp
        · simp
        · simp
        · simp
      inv_val := by
        rw [diag_mul_fin2]
        refine mat2_ext ?_ ?_ ?_ ?_
        · simp
        · simp
        · simp
        · simp }
  have h_cob := coboundary_of_conj_reducibleDiagRep h2 hc_odd ϖ r P
    (fun g ↦ (L.intRep g).1) L.conj_eq
  exact L.not_exists_coboundary hϖ hr h2 hc_odd h_cob

/-- Sharpness 2: when an inertia subgroup `I_ram` fails local upper-right vanishing
(`b(I_ram) ≠ 0`), the restricted Ribet cocycle need not vanish on `I_ram ∩ charKer`. -/
theorem ramifiedInertia_not_le_ker_dihedral (p r : ℕ) [hp : Fact p.Prime] (hr : 1 ≤ r) :
    let q : ℤ := (p : ℤ) ^ r
    let t_ram : dihedralCongruenceSubgroup q := dihedralInvC q * dihedralInvS q
    let I_ram : Subgroup (dihedralCongruenceSubgroup q) := Subgroup.zpowers t_ram
    let L := dihedralRibetLattice p r
    (dihedralRep q ℚ_[p] t_ram).1 0 1 ≠ 0 ∧
      ¬ (I_ram.comap (charKer (dihedralDetChar q ℤ_[p]) (p : ℤ_[p]) r).subtype ≤
          L.restrictedHom.ker) := by
  intro q t_ram I_ram L
  have ht01 : (t_ram.1.1 0 1 : ℤ) = 1 := by
    change ((invCGL.1 * (invSGL q).1) 0 1 : ℤ) = 1
    rw [mul_apply_fin2]
    simp [invCGL, invSGL]
  refine ⟨?_, fun h_le ↦ ?_⟩
  · change ((t_ram.1.1 0 1 : ℤ) : ℚ_[p]) ≠ 0
    rw [ht01, Int.cast_one]
    exact one_ne_zero
  · have ht_det : t_ram.1.1.det = 1 := by
      change (invCGL.1 * (invSGL q).1).det = 1
      rw [Matrix.det_mul]
      have h1 : invCGL.1.det = -1 := by simp [invCGL]
      have h2 : (invSGL q).1.det = -1 := by
        rw [Matrix.det_fin_two]
        simp only [invSGL, mat2_zero_zero, mat2_one_one, mat2_zero_one, mat2_one_zero]
        ring
      rw [h1, h2]
      norm_num
    have ht_ker : t_ram ∈ charKer (dihedralDetChar q ℤ_[p]) (p : ℤ_[p]) r := by
      rw [mem_charKer_iff]
      apply Units.ext
      rw [coe_resChar]
      change Ideal.Quotient.mk _ ((t_ram.1.1.det : ℤ) : ℤ_[p]) = 1
      rw [ht_det, Int.cast_one, map_one]
    have h_mem_comap : (⟨t_ram, ht_ker⟩ : charKer (dihedralDetChar q ℤ_[p]) (p : ℤ_[p]) r) ∈
        I_ram.comap (charKer (dihedralDetChar q ℤ_[p]) (p : ℤ_[p]) r).subtype :=
      Subgroup.mem_zpowers t_ram
    have h_in_ker := h_le h_mem_comap
    rw [MonoidHom.mem_ker] at h_in_ker
    have h_one_zero : Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ r}) (1 : ℤ_[p]) = 0 := by
      have h_val : L.kappa t_ram =
          Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ r}) (1 : ℤ_[p]) := by
        change Ideal.Quotient.mk _ ((t_ram.1.1 0 1 : ℤ) : ℤ_[p]) = _
        rw [ht01, Int.cast_one]
      rw [← h_val]
      exact Multiplicative.ofAdd.injective h_in_ker
    rw [Ideal.Quotient.eq_zero_iff_mem] at h_one_zero
    have hp_irr : Irreducible (p : ℤ_[p]) :=
      IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal (p : ℤ_[p])
        (Nat.cast_ne_zero.mpr hp.out.ne_zero) PadicInt.maximalIdeal_eq_span_p
    have h_pow_unit : IsUnit ((p : ℤ_[p]) ^ r) :=
      isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h_one_zero)
    have h_split : (p : ℤ_[p]) * (p : ℤ_[p]) ^ (r - 1) = (p : ℤ_[p]) ^ r := by
      rw [← pow_succ', Nat.sub_add_cancel hr]
    rw [← h_split] at h_pow_unit
    exact hp_irr.not_isUnit (isUnit_of_mul_isUnit_left h_pow_unit)

end GroundInstancesAndSharpness

end Iwasawa.CuspidalCongruenceLattice
