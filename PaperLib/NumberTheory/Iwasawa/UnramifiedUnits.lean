module

public import PaperLib.NumberTheory.Iwasawa.ModTateTwist
public import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
public import TauCeti.RingTheory.DedekindDomain.ValuationOfNeZero

import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.NumberTheory.NumberField.Kummer.Ramification
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Tower

/-!
# S-Unit Closures and Prime-Power Kummer Exact Sequences

Building on finite-level Tate twists and Kummer cocycles, this module develops the discrete
$G_{F, S}$-module $U_S(F_S) \le F_S^\times$ of $S$-units of the maximal $S$-ramified extension
$F_S / F$, proves radical closure of $F_S$ under $\ell^k$-th roots of elements whose valuations
outside $S$ are divisible by $\ell^k$ when $S \supseteq S_\ell$, and establishes both the
prime-power Kummer exact sequences of $U_S(F_S)$ and the outside-$S$ valuation quotient sequence
$0 \to U_S(F_S) \to F_S^\times \to Q_S(F) \to 0$.

## Main declarations

* `Iwasawa.sClosureUnits`: the $S$-unit subgroup $U_S(F_S) \le F_S^\times$.
* `Iwasawa.mem_unramifiedOutside_of_dvd_valuation`: radical unramifiedness outside $S$ for elements
  whose valuations outside $S$ are divisible by $\ell^k$ when $S \supseteq S_\ell$.
* `Iwasawa.SClosureFieldUnitsAdd`, `Iwasawa.SClosureUnitsAdd`, `Iwasawa.SClosureRootsAdd`,
  `Iwasawa.sClosureQuotient`: discrete additive $G_{F, S}$-modules for $F_S^\times$, $U_S(F_S)$,
  $\mu_n(F_S)$, and $Q_S(F) = F_S^\times / U_S(F_S)$.
* `Iwasawa.subsingleton_h1_sClosureFieldUnitsAdd`: Hilbert's Theorem 90 for $F_S / F$.
* `Iwasawa.modPadicTateTwistEquivSClosureRoots`: equivariant isomorphism
  $(\mathbb{Z} / \ell^k \mathbb{Z})(1) \simeq_+ \mu_{\ell^k}(F_S)$.
* `Iwasawa.sClosureKummerShortExact`, `Iwasawa.sClosureQuotientShortExact`.

-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
  TauCeti.ContCohomology
open scoped NumberField Pointwise Topology nonZeroDivisors

namespace PaperLib.NumberTheory.Iwasawa

universe u


/-- Compositum preservation of `Algebra.IsUnramifiedIn` inside $\overline{F}$. -/
theorem isUnramifiedIn_sup_of_subfields {F : Type u} [Field F] [NumberField F]
    (M₁ M₂ : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F M₁] [IsGalois F M₁] [FiniteDimensional F M₂] [IsGalois F M₂]
    {v : Ideal (𝓞 F)}
    (h₁ : Algebra.IsUnramifiedIn (𝓞 M₁) v) (h₂ : Algebra.IsUnramifiedIn (𝓞 M₂) v) :
    Algebra.IsUnramifiedIn (𝓞 ↥(M₁ ⊔ M₂)) v := by
  have h_inst1 : NumberField M₁ := NumberField.of_module_finite F M₁
  have h_inst2 : NumberField M₂ := NumberField.of_module_finite F M₂
  let M₃ := M₁ ⊔ M₂
  let x_inst3 : NumberField M₃ := NumberField.of_module_finite F M₃
  let L₁ : IntermediateField F M₃ := M₁.comap M₃.val
  let L₂ : IntermediateField F M₃ := M₂.comap M₃.val
  have hsup_eq : L₁ ⊔ L₂ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hle1 : M₁ ≤ (L₁ ⊔ L₂).map M₃.val := fun y hy ↦
      ⟨⟨y, (le_sup_left : M₁ ≤ M₃) hy⟩, (le_sup_left : L₁ ≤ L₁ ⊔ L₂) hy, rfl⟩
    have hle2 : M₂ ≤ (L₁ ⊔ L₂).map M₃.val := fun y hy ↦
      ⟨⟨y, (le_sup_right : M₂ ≤ M₃) hy⟩, (le_sup_right : L₂ ≤ L₁ ⊔ L₂) hy, rfl⟩
    obtain ⟨y, hy, hyx⟩ := (sup_le hle1 hle2) x.2
    exact (Subtype.ext hyx : y = x) ▸ hy
  let e₁ : L₁ ≃ₐ[F] M₁ :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, (le_sup_left : M₁ ≤ M₃) x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  let e₂ : L₂ ≃ₐ[F] M₂ :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, (le_sup_right : M₂ ≤ M₃) x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hur_sup : Algebra.IsUnramifiedIn (𝓞 ↥(L₁ ⊔ L₂)) v :=
    (Ideal.isUnramifiedIn_sup_iff v L₁ L₂).mpr
      ⟨isUnramifiedIn_congr_ringEquiv e₁ h₁, isUnramifiedIn_congr_ringEquiv e₂ h₂⟩
  exact isUnramifiedIn_congr_ringEquiv
    (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hsup_eq).symm) hur_sup

/-- An algebraic number $\alpha \in \overline{F}$ is locally integral at a height-one prime $v$
of $\mathcal{O}_F$ if there exists $s \in \mathcal{O}_F \setminus \mathfrak{p}_v$ such that
$s \cdot \alpha$ is integral over $\mathbb{Z}$. -/
@[expose]
def IsLocallyIntegralAt (F : Type u) [Field F] (v : HeightOneSpectrum (𝓞 F))
    (α : AlgebraicClosure F) : Prop :=
  ∃ s : 𝓞 F, s ∉ v.asIdeal ∧ IsIntegral ℤ (algebraMap (𝓞 F) (AlgebraicClosure F) s * α)

theorem isLocallyIntegralAt_one (F : Type u) [Field F] (v : HeightOneSpectrum (𝓞 F)) :
    IsLocallyIntegralAt F v 1 :=
  ⟨1, v.isPrime.one_notMem, by simpa using isIntegral_one⟩

theorem isLocallyIntegralAt_mul {F : Type u} [Field F] {v : HeightOneSpectrum (𝓞 F)}
    {α β : AlgebraicClosure F} (hα : IsLocallyIntegralAt F v α)
    (hβ : IsLocallyIntegralAt F v β) :
    IsLocallyIntegralAt F v (α * β) := by
  obtain ⟨s₁, hs₁, hi₁⟩ := hα
  obtain ⟨s₂, hs₂, hi₂⟩ := hβ
  refine ⟨s₁ * s₂, v.isPrime.mul_notMem hs₁ hs₂, ?_⟩
  have hmul : algebraMap (𝓞 F) (AlgebraicClosure F) (s₁ * s₂) * (α * β) =
      (algebraMap (𝓞 F) (AlgebraicClosure F) s₁ * α) *
        (algebraMap (𝓞 F) (AlgebraicClosure F) s₂ * β) := by
    rw [map_mul]
    ring
  rw [hmul]
  exact hi₁.mul hi₂

theorem isLocallyIntegralAt_smul {F : Type u} [Field F] {v : HeightOneSpectrum (𝓞 F)}
    (σ : Gal(AlgebraicClosure F/F)) {α : AlgebraicClosure F}
    (hα : IsLocallyIntegralAt F v α) :
    IsLocallyIntegralAt F v (σ α) := by
  obtain ⟨s, hs, hi⟩ := hα
  refine ⟨s, hs, ?_⟩
  let φ : AlgebraicClosure F →ₐ[ℤ] AlgebraicClosure F := σ.toRingEquiv.toRingHom.toIntAlgHom
  have hmap : algebraMap (𝓞 F) (AlgebraicClosure F) s * σ α =
      φ (algebraMap (𝓞 F) (AlgebraicClosure F) s * α) := by
    change _ = σ (algebraMap (𝓞 F) (AlgebraicClosure F) s * α)
    rw [map_mul, IsScalarTower.algebraMap_apply (𝓞 F) F (AlgebraicClosure F),
      σ.commutes (algebraMap (𝓞 F) F s)]
  rw [hmap]
  exact hi.map φ

theorem isLocallyIntegralAt_of_pow_eq {F : Type u} [Field F]
    {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (hn : 0 < n) {α β : AlgebraicClosure F}
    (hpow : β ^ n = α) (hα : IsLocallyIntegralAt F v α) :
    IsLocallyIntegralAt F v β := by
  obtain ⟨s, hs, hi⟩ := hα
  refine ⟨s, hs, (IsIntegral.pow_iff hn).mp ?_⟩
  have hrew : (algebraMap (𝓞 F) (AlgebraicClosure F) s * β) ^ n =
      algebraMap (𝓞 F) (AlgebraicClosure F) (s ^ (n - 1)) *
        (algebraMap (𝓞 F) (AlgebraicClosure F) s * α) := by
    rw [mul_pow, hpow, map_pow, ← mul_assoc, ← pow_succ,
      Nat.sub_add_cancel (Nat.succ_le_of_lt hn)]
  rw [hrew]
  exact ((Algebra.IsIntegral.isIntegral (R := ℤ) (s ^ (n - 1))).map
    (algebraMap (𝓞 F) (AlgebraicClosure F)).toIntAlgHom).mul hi

/-- On any number field $M / F$ embedded in $\overline{F}$, local integrality at $v$ coincides
with having $w$-adic valuation $\le 1$ at every prime $w$ of $\mathcal{O}_M$ lying over $v$. -/
theorem isLocallyIntegralAt_iff_valuation_le_one {F M : Type u} [Field F]
    [Field M] [NumberField M] [Algebra F M] (j : M →ₐ[F] AlgebraicClosure F)
    (v : HeightOneSpectrum (𝓞 F)) (x : M) :
    IsLocallyIntegralAt F v (j x) ↔
      ∀ w : HeightOneSpectrum (𝓞 M), w.under (𝓞 F) = v → w.valuation M x ≤ 1 := by
  let jInt : M →ₐ[ℤ] AlgebraicClosure F := j.toRingHom.toIntAlgHom
  constructor
  · rintro ⟨s, hs, hint⟩ w hw
    have hmap : algebraMap (𝓞 F) (AlgebraicClosure F) s * j x =
        jInt (algebraMap (𝓞 F) M s * x) := by
      change _ = j (algebraMap (𝓞 F) M s * x)
      rw [map_mul, IsScalarTower.algebraMap_apply (𝓞 F) F (AlgebraicClosure F),
        IsScalarTower.algebraMap_apply (𝓞 F) F M, j.commutes]
    rw [hmap] at hint
    have hintM : IsIntegral ℤ (algebraMap (𝓞 F) M s * x) :=
      (isIntegral_algHom_iff jInt j.injective).mp hint
    let y : 𝓞 M := ⟨algebraMap (𝓞 F) M s * x, hintM⟩
    have hy : (y : M) = algebraMap (𝓞 F) M s * x := rfl
    have hsM : algebraMap (𝓞 F) (𝓞 M) s ∉ w.asIdeal := by
      intro hmem
      have hcom : s ∈ (w.under (𝓞 F)).asIdeal := hmem
      rw [hw] at hcom
      exact hs hcom
    have hvals : w.valuation M (algebraMap (𝓞 F) M s) = 1 := by
      rw [IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 M) M]
      exact (w.valuation_eq_one_iff_notMem (K := M)).mpr hsM
    have hvaly : w.valuation M (y : M) ≤ 1 := w.valuation_le_one (K := M) y
    rw [hy, map_mul, hvals, one_mul] at hvaly
    exact hvaly
  · intro hval
    let I : Ideal (𝓞 M) :=
      { carrier := {r : 𝓞 M | ∃ n : 𝓞 M, x * algebraMap (𝓞 M) M r = algebraMap (𝓞 M) M n}
        add_mem' := by
          rintro r₁ r₂ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
          exact ⟨n₁ + n₂, by rw [map_add, mul_add, hn₁, hn₂, map_add]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c r ⟨n, hn⟩
          refine ⟨c * n, ?_⟩
          rw [smul_eq_mul, map_mul, ← mul_assoc, mul_comm x, mul_assoc, hn, map_mul, mul_comm] }
    have hnot_le : ¬ (I.under (𝓞 F) ≤ v.asIdeal) := by
      intro hle
      obtain ⟨Q, hIQ, hQp, hQunder⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal I hle
      have hQne : Q ≠ ⊥ := fun hbot ↦ v.ne_bot (by
        rw [← hQunder, Ideal.under_def, hbot]
        exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 M)))
      let w : HeightOneSpectrum (𝓞 M) := ⟨Q, hQp, hQne⟩
      have hw_under : w.under (𝓞 F) = v := HeightOneSpectrum.ext hQunder
      obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer (K := M) x (hval w hw_under)
      exact d.2 (hIQ ⟨n, hnd⟩)
    obtain ⟨s, hsI, hsv⟩ := Set.not_subset.mp hnot_le
    obtain ⟨n, hn⟩ := hsI
    refine ⟨s, hsv, ?_⟩
    have hmap : algebraMap (𝓞 F) (AlgebraicClosure F) s * j x =
        jInt (algebraMap (𝓞 M) M n) := by
      change _ = j (algebraMap (𝓞 M) M n)
      have h1 : algebraMap (𝓞 F) (AlgebraicClosure F) s =
          j (algebraMap (𝓞 M) M (algebraMap (𝓞 F) (𝓞 M) s)) := by
        rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 M) M,
          IsScalarTower.algebraMap_apply (𝓞 F) F M, j.commutes,
          IsScalarTower.algebraMap_apply (𝓞 F) F (AlgebraicClosure F)]
      rw [h1, ← map_mul, mul_comm, hn]
    rw [hmap]
    exact (Algebra.IsIntegral.isIntegral (R := ℤ) n).map
      (jInt.comp (algebraMap (𝓞 M) M).toIntAlgHom)

/-- The $S$-unit subgroup $U_S(F_S) \le F_S^\times$ consisting of those units $u \in F_S^\times$
such that both $u$ and $u^{-1}$ are locally integral at every prime $v \notin S$. -/
@[expose]
def sClosureUnits (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Subgroup (↥(unramifiedOutsideMaximalField F S))ˣ where
  carrier := {u | ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
    IsLocallyIntegralAt F v ((u : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) ∧
      IsLocallyIntegralAt F v
        (((u⁻¹ : (↥(unramifiedOutsideMaximalField F S))ˣ) : ↥(unramifiedOutsideMaximalField F S)) :
            AlgebraicClosure F)}
  mul_mem' {u₁ u₂} h₁ h₂ v hv := by
    refine ⟨isLocallyIntegralAt_mul (h₁ v hv).1 (h₂ v hv).1, ?_⟩
    rw [mul_inv_rev]
    exact isLocallyIntegralAt_mul (h₂ v hv).2 (h₁ v hv).2
  one_mem' v _ := ⟨isLocallyIntegralAt_one F v, isLocallyIntegralAt_one F v⟩
  inv_mem' {u} hu v hv := ⟨(hu v hv).2, by simpa using (hu v hv).1⟩

/-- Membership in `sClosureUnits` tested on any number field $M / F$ inside $F_S$. -/
theorem mem_sClosureUnits_iff_valuation_eq_one {F M : Type u} [Field F]
    [Field M] [NumberField M] [Algebra F M] {S : Set (HeightOneSpectrum (𝓞 F))}
    (j : M →ₐ[F] ↥(unramifiedOutsideMaximalField F S)) (uM : Mˣ) :
    Units.map j.toMonoidHom uM ∈ sClosureUnits F S ↔
      ∀ w : HeightOneSpectrum (𝓞 M), w.under (𝓞 F) ∉ S → w.valuation M (uM : M) = 1 := by
  let jBar : M →ₐ[F] AlgebraicClosure F := (unramifiedOutsideMaximalField F S).val.comp j
  constructor
  · intro hu w hw
    have hv1 := (isLocallyIntegralAt_iff_valuation_le_one jBar (w.under (𝓞 F)) (uM : M)).mp
      ((hu (w.under (𝓞 F)) hw).1) w rfl
    have hv2 := (isLocallyIntegralAt_iff_valuation_le_one jBar (w.under (𝓞 F))
      ((uM⁻¹ : Mˣ) : M)).mp ((hu (w.under (𝓞 F)) hw).2) w rfl
    refine eq_one_of_one_le_mul_left hv1 hv2 ?_
    rw [← map_mul, Units.mul_inv, map_one]
  · intro hw v hv
    refine ⟨(isLocallyIntegralAt_iff_valuation_le_one jBar v (uM : M)).mpr fun w hwu ↦ ?_,
      (isLocallyIntegralAt_iff_valuation_le_one jBar v ((uM⁻¹ : Mˣ) : M)).mpr fun w hwu ↦ ?_⟩
    · exact (hw w (hwu ▸ hv)).le
    · have h1 := hw w (hwu ▸ hv)
      have hmul : w.valuation M (uM : M) * w.valuation M ((uM⁻¹ : Mˣ) : M) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [h1, one_mul] at hmul
      exact hmul.le

/-- Galois invariance of `sClosureUnits F S` under `unramifiedOutsideGaloisGroup F S`. -/
theorem smul_mem_sClosureUnits {F : Type u} [Field F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (g : unramifiedOutsideGaloisGroup F S)
    {u : (↥(unramifiedOutsideMaximalField F S))ˣ} (hu : u ∈ sClosureUnits F S) :
    g • u ∈ sClosureUnits F S := by
  obtain ⟨σ, hσ⟩ := surjective_unramifiedOutsideMk F S g
  intro v hv
  have h1 : (((g • u : (↥(unramifiedOutsideMaximalField F S))ˣ) :
      ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) =
      (galAut σ) ((u : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) := by
    rw [← hσ, unramifiedOutsideMk_apply]
    exact (galAut σ).restrictNormal_commutes
      (unramifiedOutsideMaximalField F S) (u : ↥(unramifiedOutsideMaximalField F S))
  have h2 : ((((g • u)⁻¹ : (↥(unramifiedOutsideMaximalField F S))ˣ) :
      ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) =
      (galAut σ) (((u⁻¹ : (↥(unramifiedOutsideMaximalField F S))ˣ) :
          ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) := by
    rw [← smul_inv', ← hσ, unramifiedOutsideMk_apply]
    exact (galAut σ).restrictNormal_commutes
      (unramifiedOutsideMaximalField F S) ((u⁻¹ : (↥(unramifiedOutsideMaximalField F S))ˣ) :
          ↥(unramifiedOutsideMaximalField F S))
  rw [h1, h2]
  exact ⟨isLocallyIntegralAt_smul (galAut σ) (hu v hv).1,
    isLocallyIntegralAt_smul (galAut σ) (hu v hv).2⟩

/-- Every root of unity in $F_S^\times$ belongs to `sClosureUnits F S`. -/
theorem rootsOfUnity_le_sClosureUnits {F : Type u} [Field F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {n : ℕ} (hn : 0 < n)
    (ζ : rootsOfUnity n (↥(unramifiedOutsideMaximalField F S))) :
    (ζ : (↥(unramifiedOutsideMaximalField F S))ˣ) ∈ sClosureUnits F S := by
  intro v _
  have hpow1 : (((ζ : (↥(unramifiedOutsideMaximalField F S))ˣ) :
      ↥(unramifiedOutsideMaximalField F S)) :
      AlgebraicClosure F) ^ n = 1 := by
    have h := (mem_rootsOfUnity n ζ.1).mp ζ.2
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one] at h
    exact congrArg (Subtype.val : ↥(unramifiedOutsideMaximalField F S) → AlgebraicClosure F) h
  have hpow2 : (((((ζ : (↥(unramifiedOutsideMaximalField F S))ˣ)⁻¹) :
      (↥(unramifiedOutsideMaximalField F S))ˣ) :
      ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) ^ n = 1 := by
    have h := (mem_rootsOfUnity n (ζ⁻¹).1).mp (ζ⁻¹).2
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one] at h
    exact congrArg (Subtype.val : ↥(unramifiedOutsideMaximalField F S) → AlgebraicClosure F) h
  exact ⟨isLocallyIntegralAt_of_pow_eq hn hpow1 (isLocallyIntegralAt_one F v),
    isLocallyIntegralAt_of_pow_eq hn hpow2 (isLocallyIntegralAt_one F v)⟩

/-- Any $\ell^k$-th root in $\overline{F}$ of an element of $M^\times$ (for $M / F$ finite Galois
unramified outside $S$) whose valuations outside $S$ are divisible by $\ell^k$ belongs to
`unramifiedOutsideMaximalField F S` when `primesAboveSet F ℓ ⊆ S`. -/
theorem mem_unramifiedOutside_of_dvd_valuation {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) (k : ℕ)
    {M : IntermediateField F (AlgebraicClosure F)} [FiniteDimensional F M]
    [NumberField M]
    (hurM : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal)
    (b : Mˣ)
    (hb : ∀ w : HeightOneSpectrum (𝓞 M), w.under (𝓞 F) ∉ S →
      ((ℓ ^ k : ℕ) : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero b))
    {β : AlgebraicClosure F} (hβ : β ^ ℓ ^ k = ((b : M) : AlgebraicClosure F)) :
    β ∈ unramifiedOutsideMaximalField F S := by
  have hlk_pos : 0 < ℓ ^ k := pow_pos hℓ.out.pos k
  let E₁ : IntermediateField F (AlgebraicClosure F) := M ⊔ IntermediateField.adjoin F {β}
  have hβ_int : IsIntegral F β :=
    (IsIntegral.pow_iff hlk_pos).mp
      (hβ ▸ Algebra.IsIntegral.isIntegral ((b : M) : AlgebraicClosure F))
  have h_inst4 : FiniteDimensional F (IntermediateField.adjoin F {β}) :=
    IntermediateField.adjoin.finiteDimensional hβ_int
  have h_inst5 : FiniteDimensional F E₁ := inferInstance
  have h_inst6 : NumberField E₁ := NumberField.of_module_finite F E₁
  let N : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.normalClosure F E₁ (AlgebraicClosure F)
  have hfin_N : FiniteDimensional F N := normalClosure.is_finiteDimensional F E₁ _
  have hgal_N : IsGalois F N :=
    { to_isSeparable := Algebra.IsSeparable.of_integral F N
      to_normal := normalClosure.normal F E₁ _ }
  have h_inst7 : NumberField N := NumberField.of_module_finite F N
  have hM_le_E₁ : M ≤ E₁ := le_sup_left
  have hβ_mem_E₁ : β ∈ E₁ :=
    (le_sup_right : IntermediateField.adjoin F {β} ≤ E₁)
      (IntermediateField.mem_adjoin_simple_self F β)
  have hE₁_le_N : E₁ ≤ N := IntermediateField.le_normalClosure E₁
  let incM : M →ₐ[F] E₁ := IntermediateField.inclusion hM_le_E₁
  let x_inst8 : Algebra M E₁ := incM.toRingHom.toAlgebra
  have h_inst9 : IsScalarTower F M E₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let βE : E₁ := ⟨β, hβ_mem_E₁⟩
  have hE₁_gen : IntermediateField.adjoin M {βE} = (⊤ : IntermediateField M E₁) := by
    rw [eq_top_iff]
    intro x _
    let subF : IntermediateField F (AlgebraicClosure F) :=
      ((IntermediateField.adjoin M {βE}).restrictScalars F).map E₁.val
    have hle1 : M ≤ subF := fun m hm ↦
      ⟨(⟨m, hM_le_E₁ hm⟩ : E₁),
        IntermediateField.algebraMap_mem (IntermediateField.adjoin M {βE}) (⟨m, hm⟩ : M), rfl⟩
    have hle2 : IntermediateField.adjoin F {β} ≤ subF := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨βE, IntermediateField.mem_adjoin_simple_self M βE, rfl⟩
    obtain ⟨y, hy, hyx⟩ := (sup_le hle1 hle2) x.2
    exact (Subtype.ext hyx : y = x) ▸ hy
  have hur_E₁ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      Algebra.IsUnramifiedIn (𝓞 E₁) v.asIdeal := by
    intro v hvS Q hQp hQl
    have h_inst10 : Q.IsPrime := hQp
    have h_inst11 : Q.LiesOver v.asIdeal := hQl
    let P₁ : Ideal (𝓞 M) := Q.under (𝓞 M)
    have hP₁p : P₁.IsPrime := Q.comap_isPrime _
    have h_inst12 : P₁.IsPrime := hP₁p
    have h_inst13 : Q.LiesOver P₁ := ⟨rfl⟩
    have hP₁_lies : P₁.LiesOver v.asIdeal :=
      ⟨by rw [hQl.over, Ideal.under_def, Ideal.under_def,
        IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 M) (𝓞 E₁), Ideal.comap_comap]⟩
    have h_inst14 : P₁.LiesOver v.asIdeal := hP₁_lies
    have hP₁_ne : P₁ ≠ ⊥ := fun hbot ↦ v.ne_bot (by
      rw [hP₁_lies.over, Ideal.under_def, hbot]
      exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 M)))
    let w : HeightOneSpectrum (𝓞 M) := ⟨P₁, hP₁p, hP₁_ne⟩
    have hw_under : w.under (𝓞 F) = v := HeightOneSpectrum.ext hP₁_lies.over.symm
    have hlv : (ℓ : 𝓞 F) ∉ v.asIdeal := fun hm ↦ hvS (hSℓ ((mem_primesAboveSet_iff).mpr hm))
    have hln_w : ((ℓ ^ k : ℕ) : 𝓞 M) ∉ w.asIdeal := by
      intro hm
      rw [Nat.cast_pow] at hm
      have hm1 : (ℓ : 𝓞 M) ∈ P₁ := hP₁p.mem_of_pow_mem k hm
      exact hlv (hP₁_lies.over ▸ Ideal.mem_comap.mpr (by simpa using hm1))
    obtain ⟨m, hm⟩ := hb w (hw_under ▸ hvS)
    obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer M
    have hπ_ne : π ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hπ
      exact WithZero.coe_ne_zero hπ.symm
    let πu : Mˣ := Units.mk0 π hπ_ne
    let a_w : M := (b : M) * ((πu ^ (((ℓ ^ k : ℕ) : ℤ) * m) : Mˣ) : M)
    let α_w : E₁ := βE * algebraMap M E₁ ((πu ^ m : Mˣ) : M)
    have hα_pow : α_w ^ ℓ ^ k = algebraMap M E₁ a_w := by
      simp only [α_w, a_w, mul_pow, map_mul]
      congr 1
      · exact Subtype.ext hβ
      · rw [← map_pow, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
          ← zpow_natCast, ← zpow_mul, mul_comm m]
    have ha_val : w.valuation M a_w = 1 := by
      have hb_val : w.valuation M (b : M) = WithZero.exp (((ℓ ^ k : ℕ) : ℤ) * m) := by
        rw [← w.valuationOfNeZero_eq b]
        exact congrArg WithZero.coe (Multiplicative.toAdd.injective hm)
      have hπ_zpow : w.valuation M ((πu ^ (((ℓ ^ k : ℕ) : ℤ) * m) : Mˣ) : M) =
          WithZero.exp (-(((ℓ ^ k : ℕ) : ℤ) * m)) := by
        rw [Units.val_zpow_eq_zpow_val, map_zpow₀, show (πu : M) = π from rfl, hπ,
          ← WithZero.exp_zsmul, zsmul_eq_mul, Int.cast_id, mul_neg, mul_one]
      rw [map_mul, hb_val, hπ_zpow, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    have hgen_w : IntermediateField.adjoin M {α_w} = (⊤ : IntermediateField M E₁) := by
      rw [eq_top_iff, ← hE₁_gen, IntermediateField.adjoin_simple_le_iff]
      have hβ_eq : βE = α_w * algebraMap M E₁ (((πu ^ m)⁻¹ : Mˣ) : M) := by
        simp only [α_w, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
      rw [hβ_eq]
      exact mul_mem (IntermediateField.mem_adjoin_simple_self M α_w)
        (IntermediateField.algebraMap_mem _ _)
    have h_inst15 : Algebra.IsUnramifiedAt (𝓞 F) P₁ := hurM v hvS P₁ hP₁p hP₁_lies
    have h_inst16 : Algebra.IsUnramifiedAt (𝓞 M) Q :=
      TauCeti.NumberField.isUnramifiedIn_of_pow_eq_of_valuation_eq_one hgen_w hα_pow
        hln_w ha_val Q hQp ⟨rfl⟩
    exact Algebra.IsUnramifiedAt.comp P₁ Q
  have hur_N : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      Algebra.IsUnramifiedIn (𝓞 N) v.asIdeal := by
    intro v hvS
    let E₁N : IntermediateField F N := E₁.comap N.val
    let eE₁ : E₁N ≃ₐ[F] E₁ :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, hE₁_le_N x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have hur_E₁N : Algebra.IsUnramifiedIn (𝓞 E₁N) v.asIdeal :=
      isUnramifiedIn_congr_ringEquiv eE₁ (hur_E₁ v hvS)
    have hur_nc : Algebra.IsUnramifiedIn (𝓞 ↥(IntermediateField.normalClosure F E₁N N))
        v.asIdeal :=
      (Ideal.isUnramifiedIn_normalClosure_iff v.asIdeal E₁N).mpr hur_E₁N
    have hnc_top : IntermediateField.normalClosure F E₁N N = ⊤ := by
      rw [eq_top_iff]
      intro x _
      let subN : IntermediateField F (AlgebraicClosure F) :=
        (IntermediateField.normalClosure F E₁N N).map N.val
      have hE₁_sub : E₁ ≤ subN := fun y hy ↦
        ⟨⟨y, hE₁_le_N hy⟩, IntermediateField.le_normalClosure E₁N hy, rfl⟩
      have h_inst17 : Normal F subN := by
        let eSub := IntermediateField.equivMap (IntermediateField.normalClosure F E₁N N) N.val
        exact Normal.of_algEquiv eSub
      have hN_le : N ≤ subN :=
        (IntermediateField.normalClosure_mono E₁ subN hE₁_sub).trans_eq
          (IntermediateField.normalClosure_of_normal subN)
      obtain ⟨z, hz, hzx⟩ := hN_le x.2
      exact (Subtype.ext hzx : z = x) ▸ hz
    exact isUnramifiedIn_congr_ringEquiv
      (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hnc_top).symm) hur_nc
  have hN_le : N ≤ unramifiedOutsideMaximalField F S := by
    rw [unramifiedOutsideMaximalField_def]
    exact le_sSup ⟨hfin_N, hgal_N, hur_N⟩
  exact hN_le (hE₁_le_N hβ_mem_E₁)

/-- Surjectivity of the $\ell^k$-th power map on `sClosureUnits F S` when `S ⊇ S_ℓ`. -/
theorem exists_pow_eq_sClosureUnits {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) (k : ℕ) (u : sClosureUnits F S) :
    ∃ w : sClosureUnits F S, w ^ ℓ ^ k = u := by
  have hlk_pos : 0 < ℓ ^ k := pow_pos hℓ.out.pos k
  have hlk_ne : ℓ ^ k ≠ 0 := hlk_pos.ne'
  obtain ⟨M, ⟨hfinM, hgalM, hurM⟩, huM, -⟩ :=
    exists_galois_unramifiedOutside_pair u.1.1.2 (unramifiedOutsideMaximalField F S).one_mem
  have h_inst18 : FiniteDimensional F M := hfinM
  have h_inst19 : IsGalois F M := hgalM
  have h_inst20 : NumberField M := NumberField.of_module_finite F M
  have hu_ne : (⟨(u.1.1 : AlgebraicClosure F), huM⟩ : M) ≠ 0 := fun h0 ↦
    u.1.ne_zero (Subtype.ext (congrArg (Subtype.val : M → AlgebraicClosure F) h0))
  let b : Mˣ := Units.mk0 ⟨(u.1.1 : AlgebraicClosure F), huM⟩ hu_ne
  let jM : M →ₐ[F] ↥(unramifiedOutsideMaximalField F S) :=
    IntermediateField.inclusion (by
      rw [unramifiedOutsideMaximalField_def]
      exact le_sSup ⟨hfinM, hgalM, hurM⟩)
  have hmap_b : Units.map jM.toMonoidHom b = u.1 := Units.ext (Subtype.ext rfl)
  have hb_val : ∀ w : HeightOneSpectrum (𝓞 M), w.under (𝓞 F) ∉ S →
      w.valuation M (b : M) = 1 :=
    (mem_sClosureUnits_iff_valuation_eq_one jM b).mp (hmap_b ▸ u.2)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq ((b : M) : AlgebraicClosure F) hlk_pos
  have hβ_mem : β ∈ unramifiedOutsideMaximalField F S :=
    mem_unramifiedOutside_of_dvd_valuation hSℓ k hurM b
      (fun w hw ↦ by
        rw [(w.valuationOfNeZero_eq_one_iff b).mpr (hb_val w hw), toAdd_one]
        exact dvd_zero _) hβ
  have hβ_ne : (⟨β, hβ_mem⟩ : ↥(unramifiedOutsideMaximalField F S)) ≠ 0 := fun h0 ↦ by
    have h0' : β = 0 := congrArg (Subtype.val : ↥(unramifiedOutsideMaximalField F S) →
        AlgebraicClosure F) h0
    rw [h0', zero_pow hlk_ne] at hβ
    exact b.ne_zero (Subtype.ext hβ.symm)
  let wu : (↥(unramifiedOutsideMaximalField F S))ˣ := Units.mk0 ⟨β, hβ_mem⟩ hβ_ne
  have hwu_pow : wu ^ ℓ ^ k = u.1 := Units.ext (Subtype.ext hβ)
  have hwu_mem : wu ∈ sClosureUnits F S := by
    intro v hv
    have hpow2 : (((wu⁻¹ : (↥(unramifiedOutsideMaximalField F S))ˣ) :
        ↥(unramifiedOutsideMaximalField F S)) :
        AlgebraicClosure F) ^ ℓ ^ k =
        (((u.1⁻¹ : (↥(unramifiedOutsideMaximalField F S))ˣ) :
            ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) := by
      have hinv : (wu⁻¹) ^ ℓ ^ k = u.1⁻¹ := by
        rw [inv_pow, hwu_pow]
      rw [Units.ext_iff, Units.val_pow_eq_pow_val] at hinv
      exact congrArg (Subtype.val : ↥(unramifiedOutsideMaximalField F S) → AlgebraicClosure F) hinv
    exact ⟨isLocallyIntegralAt_of_pow_eq hlk_pos hβ (u.2 v hv).1,
      isLocallyIntegralAt_of_pow_eq hlk_pos hpow2 (u.2 v hv).2⟩
  exact ⟨⟨wu, hwu_mem⟩, Subtype.ext hwu_pow⟩

/-- Discrete additive $G_{F, S}$-module of all nonzero elements $F_S^\times$. -/
@[scoped ext]
structure SClosureFieldUnitsAdd (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Type u where
  /-- Underlying multiplicative unit in $F_S^\times$. -/
  toMul : (↥(unramifiedOutsideMaximalField F S))ˣ

namespace SClosureFieldUnitsAdd

variable {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}

/-- Additive commutative group structure on `SClosureFieldUnitsAdd F S`. -/
scoped instance instAddCommGroup : AddCommGroup (SClosureFieldUnitsAdd F S) :=
  Equiv.addCommGroup
    ⟨fun x ↦ Additive.ofMul x.toMul, fun x ↦ ⟨Additive.toMul x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[scoped simp] theorem toMul_zero : (0 : SClosureFieldUnitsAdd F S).toMul = 1 := rfl

@[scoped simp]
theorem toMul_add (x y : SClosureFieldUnitsAdd F S) : (x + y).toMul = x.toMul * y.toMul := rfl

@[scoped simp] theorem toMul_neg (x : SClosureFieldUnitsAdd F S) : (-x).toMul = x.toMul⁻¹ := rfl

@[scoped simp]
theorem toMul_sub (x y : SClosureFieldUnitsAdd F S) : (x - y).toMul = x.toMul / y.toMul := rfl

@[scoped simp]
theorem toMul_nsmul (k : ℕ) (x : SClosureFieldUnitsAdd F S) :
    (k • x).toMul = x.toMul ^ k := by
  induction k with
  | zero => rw [zero_nsmul, toMul_zero, pow_zero]
  | succ k ih => rw [succ_nsmul, toMul_add, ih, pow_succ]

/-- Discrete topology on `SClosureFieldUnitsAdd F S`. -/
scoped instance instTopologicalSpace : TopologicalSpace (SClosureFieldUnitsAdd F S) := ⊥

scoped instance instDiscreteTopology : DiscreteTopology (SClosureFieldUnitsAdd F S) := ⟨rfl⟩

scoped instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SClosureFieldUnitsAdd F S) := ⟨⟩

/-- Galois action of $G_{F, S}$ on `SClosureFieldUnitsAdd F S`. -/
scoped instance instDistribMulAction :
    DistribMulAction (unramifiedOutsideGaloisGroup F S) (SClosureFieldUnitsAdd F S) where
  smul g x := ⟨g • x.toMul⟩
  one_smul x := SClosureFieldUnitsAdd.ext (one_smul _ x.toMul)
  mul_smul g h x := SClosureFieldUnitsAdd.ext (mul_smul g h x.toMul)
  smul_zero g := SClosureFieldUnitsAdd.ext (smul_one g)
  smul_add g x y := SClosureFieldUnitsAdd.ext (smul_mul' g x.toMul y.toMul)

@[scoped simp]
theorem toMul_smul (g : unramifiedOutsideGaloisGroup F S) (x : SClosureFieldUnitsAdd F S) :
    (g • x).toMul = g • x.toMul := rfl

scoped instance instContinuousSMul :
    ContinuousSMul (unramifiedOutsideGaloisGroup F S) (SClosureFieldUnitsAdd F S) :=
  continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ by
    have hint : IsIntegral F ((x.toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) :
        ↥(unramifiedOutsideMaximalField F S)) :=
      Algebra.IsIntegral.isIntegral (R := F) _
    convert (x.toMul : (↥(unramifiedOutsideMaximalField F S))ˣ).stabilizer_isOpen_of_isIntegral hint
      using 1
    ext g
    simp [MulAction.mem_stabilizer_iff, SClosureFieldUnitsAdd.ext_iff]

end SClosureFieldUnitsAdd

attribute [scoped instance] SClosureFieldUnitsAdd.instAddCommGroup
  SClosureFieldUnitsAdd.instTopologicalSpace SClosureFieldUnitsAdd.instDiscreteTopology
  SClosureFieldUnitsAdd.instIsTopologicalAddGroup SClosureFieldUnitsAdd.instDistribMulAction
  SClosureFieldUnitsAdd.instContinuousSMul
attribute [scoped simp] SClosureFieldUnitsAdd.toMul_zero SClosureFieldUnitsAdd.toMul_add
  SClosureFieldUnitsAdd.toMul_neg SClosureFieldUnitsAdd.toMul_sub
  SClosureFieldUnitsAdd.toMul_nsmul SClosureFieldUnitsAdd.toMul_smul

/-- Hilbert's Theorem 90 for $F_S / F$: $H^1_{\mathrm{cont}}(G_{F, S}, F_S^\times) = 0$. -/
theorem subsingleton_h1_sClosureFieldUnitsAdd (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Subsingleton (H1 (unramifiedOutsideGaloisGroup F S) (SClosureFieldUnitsAdd F S)) := by
  let L := ↥(unramifiedOutsideMaximalField F S)
  let x_inst21 : TopologicalSpace (Additive Lˣ) := ⊥
  have h_inst22 : DiscreteTopology (Additive Lˣ) := ⟨rfl⟩
  have h_inst23 : ContinuousSMul Gal(L/F) (Additive Lˣ) :=
    continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦
      x.toMul.stabilizer_isOpen_of_isIntegral (Algebra.IsIntegral.isIntegral (R := F) _)
  have h_inst24 : Subsingleton (H1 Gal(L/F) (Additive Lˣ)) :=
    TauCeti.subsingleton_H1_additive_units (K := F) (L := L)
  let e : SClosureFieldUnitsAdd F S ≃+ Additive Lˣ :=
    { toFun := fun x ↦ Additive.ofMul x.toMul
      invFun := fun x ↦ ⟨Additive.toMul x⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact (explicitMap1Equiv (unramifiedOutsideGaloisGroup F S) (SClosureFieldUnitsAdd F S)
    Gal(L/F) (Additive Lˣ) (ContinuousMulEquiv.refl _) e
    continuous_of_discreteTopology continuous_of_discreteTopology
    (fun _ _ ↦ rfl)).toEquiv.subsingleton

/-- Discrete additive $G_{F, S}$-module of $S$-units $U_S(F_S)$. -/
@[scoped ext]
structure SClosureUnitsAdd (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Type u where
  /-- Underlying $S$-unit in `sClosureUnits F S`. -/
  toMul : ↥(sClosureUnits F S)

namespace SClosureUnitsAdd

variable {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}

/-- Additive commutative group structure on `SClosureUnitsAdd F S`. -/
scoped instance instAddCommGroup : AddCommGroup (SClosureUnitsAdd F S) :=
  Equiv.addCommGroup
    ⟨fun x ↦ Additive.ofMul x.toMul, fun x ↦ ⟨Additive.toMul x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[scoped simp] theorem toMul_zero : (0 : SClosureUnitsAdd F S).toMul = 1 := rfl

@[scoped simp]
theorem toMul_add (x y : SClosureUnitsAdd F S) : (x + y).toMul = x.toMul * y.toMul := rfl

@[scoped simp] theorem toMul_neg (x : SClosureUnitsAdd F S) : (-x).toMul = x.toMul⁻¹ := rfl

@[scoped simp]
theorem toMul_nsmul (k : ℕ) (x : SClosureUnitsAdd F S) :
    (k • x).toMul = x.toMul ^ k := by
  induction k with
  | zero => rw [zero_nsmul, toMul_zero, pow_zero]
  | succ k ih => rw [succ_nsmul, toMul_add, ih, pow_succ]

/-- Discrete topology on `SClosureUnitsAdd F S`. -/
scoped instance instTopologicalSpace : TopologicalSpace (SClosureUnitsAdd F S) := ⊥

scoped instance instDiscreteTopology : DiscreteTopology (SClosureUnitsAdd F S) := ⟨rfl⟩

scoped instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SClosureUnitsAdd F S) := ⟨⟩

/-- Galois action of $G_{F, S}$ on `SClosureUnitsAdd F S`. -/
scoped instance instDistribMulAction :
    DistribMulAction (unramifiedOutsideGaloisGroup F S) (SClosureUnitsAdd F S) where
  smul g x := ⟨⟨g • x.toMul.1, smul_mem_sClosureUnits g x.toMul.2⟩⟩
  one_smul x := SClosureUnitsAdd.ext (Subtype.ext (one_smul _ x.toMul.1))
  mul_smul g h x := SClosureUnitsAdd.ext (Subtype.ext (mul_smul g h x.toMul.1))
  smul_zero g := SClosureUnitsAdd.ext (Subtype.ext (smul_one g))
  smul_add g x y := SClosureUnitsAdd.ext (Subtype.ext (smul_mul' g x.toMul.1 y.toMul.1))

@[scoped simp]
theorem coe_toMul_smul (g : unramifiedOutsideGaloisGroup F S) (x : SClosureUnitsAdd F S) :
    ((g • x).toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) = g • (x.toMul :
        (↥(unramifiedOutsideMaximalField F S))ˣ) := rfl

scoped instance instContinuousSMul :
    ContinuousSMul (unramifiedOutsideGaloisGroup F S) (SClosureUnitsAdd F S) :=
  continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ by
    have hint : IsIntegral F ((x.toMul.1 : (↥(unramifiedOutsideMaximalField F S))ˣ) :
        ↥(unramifiedOutsideMaximalField F S)) :=
      Algebra.IsIntegral.isIntegral (R := F) _
    convert (x.toMul.1 : (↥(unramifiedOutsideMaximalField F S))ˣ).stabilizer_isOpen_of_isIntegral
        hint
      using 1
    ext g
    simp [MulAction.mem_stabilizer_iff, SClosureUnitsAdd.ext_iff, Subtype.ext_iff]

end SClosureUnitsAdd

attribute [scoped instance] SClosureUnitsAdd.instAddCommGroup
  SClosureUnitsAdd.instTopologicalSpace SClosureUnitsAdd.instDiscreteTopology
  SClosureUnitsAdd.instIsTopologicalAddGroup SClosureUnitsAdd.instDistribMulAction
  SClosureUnitsAdd.instContinuousSMul
attribute [scoped simp] SClosureUnitsAdd.toMul_zero SClosureUnitsAdd.toMul_add
  SClosureUnitsAdd.toMul_neg SClosureUnitsAdd.toMul_nsmul SClosureUnitsAdd.coe_toMul_smul

/-- Discrete additive $G_{F, S}$-module of $n$-th roots of unity $\mu_n(F_S)$. -/
@[scoped ext]
structure SClosureRootsAdd (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) : Type u where
  /-- Underlying $n$-th root of unity in $F_S^\times$. -/
  toMul : rootsOfUnity n (↥(unramifiedOutsideMaximalField F S))

namespace SClosureRootsAdd

variable {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} {n : ℕ}

/-- Additive commutative group structure on `SClosureRootsAdd F S n`. -/
scoped instance instAddCommGroup : AddCommGroup (SClosureRootsAdd F S n) :=
  Equiv.addCommGroup
    ⟨fun x ↦ Additive.ofMul x.toMul, fun x ↦ ⟨Additive.toMul x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[scoped simp] theorem toMul_zero : (0 : SClosureRootsAdd F S n).toMul = 1 := rfl

@[scoped simp]
theorem toMul_add (x y : SClosureRootsAdd F S n) : (x + y).toMul = x.toMul * y.toMul := rfl

@[scoped simp] theorem toMul_neg (x : SClosureRootsAdd F S n) : (-x).toMul = x.toMul⁻¹ := rfl

@[scoped simp]
theorem toMul_nsmul (k : ℕ) (x : SClosureRootsAdd F S n) :
    (k • x).toMul = x.toMul ^ k := by
  induction k with
  | zero => rw [zero_nsmul, toMul_zero, pow_zero]
  | succ k ih => rw [succ_nsmul, toMul_add, ih, pow_succ]

theorem nsmul_self_eq_zero (x : SClosureRootsAdd F S n) : n • x = 0 := by
  ext1
  rw [toMul_nsmul, toMul_zero]
  exact Subtype.ext ((mem_rootsOfUnity n x.toMul.1).mp x.toMul.2)

/-- Discrete topology on `SClosureRootsAdd F S n`. -/
scoped instance instTopologicalSpace : TopologicalSpace (SClosureRootsAdd F S n) := ⊥

scoped instance instDiscreteTopology : DiscreteTopology (SClosureRootsAdd F S n) := ⟨rfl⟩

scoped instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SClosureRootsAdd F S n) := ⟨⟩

/-- Galois action of $G_{F, S}$ on `SClosureRootsAdd F S n`. -/
scoped instance instDistribMulAction :
    DistribMulAction (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S n) where
  smul g x := ⟨g • x.toMul⟩
  one_smul x := SClosureRootsAdd.ext (one_smul _ x.toMul)
  mul_smul g h x := SClosureRootsAdd.ext (mul_smul g h x.toMul)
  smul_zero g := SClosureRootsAdd.ext (smul_one g)
  smul_add g x y := SClosureRootsAdd.ext (smul_mul' g x.toMul y.toMul)

@[scoped simp]
theorem coe_toMul_smul (g : unramifiedOutsideGaloisGroup F S) (x : SClosureRootsAdd F S n) :
    ((g • x).toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) = g • (x.toMul :
        (↥(unramifiedOutsideMaximalField F S))ˣ) := rfl

scoped instance instContinuousSMul :
    ContinuousSMul (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S n) :=
  continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ by
    have hint : IsIntegral F (((x.toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) :
        (↥(unramifiedOutsideMaximalField F S))ˣ) : ↥(unramifiedOutsideMaximalField F S)) :=
      Algebra.IsIntegral.isIntegral (R := F) _
    convert ((x.toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) :
      (↥(unramifiedOutsideMaximalField F S))ˣ).stabilizer_isOpen_of_isIntegral hint using 1
    ext g
    simp [MulAction.mem_stabilizer_iff, SClosureRootsAdd.ext_iff, Subtype.ext_iff]

end SClosureRootsAdd

attribute [scoped instance] SClosureRootsAdd.instAddCommGroup
  SClosureRootsAdd.instTopologicalSpace SClosureRootsAdd.instDiscreteTopology
  SClosureRootsAdd.instIsTopologicalAddGroup SClosureRootsAdd.instDistribMulAction
  SClosureRootsAdd.instContinuousSMul
attribute [scoped simp] SClosureRootsAdd.toMul_zero SClosureRootsAdd.toMul_add
  SClosureRootsAdd.toMul_neg SClosureRootsAdd.toMul_nsmul SClosureRootsAdd.coe_toMul_smul

private theorem pow_mod_eq_pow_of_pow_eq_one {M : Type*} [Monoid M] {ζ : M} {n : ℕ}
    (h : ζ ^ n = 1) (m : ℕ) : ζ ^ (m % n) = ζ ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, h, one_pow, one_mul]

/-- Equivariant isomorphism $(\mathbb{Z} / \ell^k \mathbb{Z})(1) \simeq_+ \mu_{\ell^k}(F_S)$
determined by `primRootTower ℓ F k` when `primesAboveSet F ℓ ⊆ S`. -/
@[expose]
def modPadicTateTwistEquivSClosureRoots {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (k : ℕ) :
    ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) k 1 ≃+
      SClosureRootsAdd F S (ℓ ^ k) := by
  have hlk_ne : ℓ ^ k ≠ 0 := pow_ne_zero k hℓ.out.ne_zero
  have h_inst25 : NeZero (ℓ ^ k) := ⟨hlk_ne⟩
  let ζbar : AlgebraicClosure F := (primRootTower ℓ F k).1
  have hζbar : IsPrimitiveRoot ζbar (ℓ ^ k) := (primRootTower ℓ F k).2
  have hζ_mem : ζbar ∈ unramifiedOutsideMaximalField F S :=
    kummer_mem_unramifiedOutsideMaximalField hSℓ k 1 (by simpa using hζbar.pow_eq_one)
  let ζFS : ↥(unramifiedOutsideMaximalField F S) := ⟨ζbar, hζ_mem⟩
  have hζFS : IsPrimitiveRoot ζFS (ℓ ^ k) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨Subtype.ext hζbar.pow_eq_one, fun m hm ↦ hζbar.dvd_of_pow_eq_one m ?_⟩
    exact congrArg (Subtype.val : ↥(unramifiedOutsideMaximalField F S) → AlgebraicClosure F) hm
  let toRoot : ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) k 1 →
      SClosureRootsAdd F S (ℓ ^ k) := fun x ↦
    ⟨rootsOfUnity.mkOfPowEq (ζFS ^ x.val.val) (by
      rw [← pow_mul, mul_comm, pow_mul, hζFS.pow_eq_one, one_pow])⟩
  let toRootHom : ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) k 1 →+
      SClosureRootsAdd F S (ℓ ^ k) :=
    { toFun := toRoot
      map_zero' := by
        ext1
        exact rootsOfUnity.coe_injective (by simp [toRoot])
      map_add' := fun x₁ x₂ ↦ by
        ext1
        apply rootsOfUnity.coe_injective
        change ζFS ^ (x₁.val + x₂.val).val = ζFS ^ x₁.val.val * ζFS ^ x₂.val.val
        rw [← pow_add, ZMod.val_add]
        exact pow_mod_eq_pow_of_pow_eq_one hζFS.pow_eq_one _ }
  refine AddEquiv.ofBijective toRootHom
    ⟨fun x₁ x₂ h ↦ by
      have hpow : ζFS ^ x₁.val.val = ζFS ^ x₂.val.val :=
        congrArg (fun z : SClosureRootsAdd F S (ℓ ^ k) ↦
          ((z.toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) :
              ↥(unramifiedOutsideMaximalField F S))) h
      exact ModPadicTateTwist.ext <| ZMod.val_injective _ <|
        hζFS.pow_inj (ZMod.val_lt x₁.val) (ZMod.val_lt x₂.val) hpow,
     fun y ↦ by
      obtain ⟨i, hi_lt, hi⟩ :=
        (hζFS.isUnit_unit hlk_ne).eq_pow_of_mem_rootsOfUnity y.toMul.2
      refine ⟨⟨(i : ZMod (ℓ ^ k))⟩, ?_⟩
      ext1
      apply rootsOfUnity.coe_injective
      change ζFS ^ ((i : ZMod (ℓ ^ k)).val) = ((y.toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) :
          _)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi_lt]
      simpa using congrArg Units.val hi⟩

/-- $G_{F, S}$-equivariance of `modPadicTateTwistEquivSClosureRoots`. -/
theorem modPadicTateTwistEquivSClosureRoots_smul {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (k : ℕ)
    (g : unramifiedOutsideGaloisGroup F S)
    (x : ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) k 1) :
    modPadicTateTwistEquivSClosureRoots F S hSℓ k (g • x) =
      g • modPadicTateTwistEquivSClosureRoots F S hSℓ k x := by
  have hlk_ne : ℓ ^ k ≠ 0 := pow_ne_zero k hℓ.out.ne_zero
  have h_inst26 : NeZero (ℓ ^ k) := ⟨hlk_ne⟩
  obtain ⟨σ, rfl⟩ := surjective_unramifiedOutsideMk F S g
  ext1
  apply rootsOfUnity.coe_injective
  apply Subtype.ext
  let ζbar : AlgebraicClosure F := (primRootTower ℓ F k).1
  have hζbar : IsPrimitiveRoot ζbar (ℓ ^ k) := (primRootTower ℓ F k).2
  have hlhs : ((((modPadicTateTwistEquivSClosureRoots F S hSℓ k
      (unramifiedOutsideMk F S σ • x)).toMul :
        (↥(unramifiedOutsideMaximalField F S))ˣ) : ↥(unramifiedOutsideMaximalField F S)) :
            AlgebraicClosure F) =
      ζbar ^ (unramifiedOutsideMk F S σ • x).val.val := rfl
  have hrhs_base : ((((modPadicTateTwistEquivSClosureRoots F S hSℓ k x).toMul :
      (↥(unramifiedOutsideMaximalField F S))ˣ) : ↥(unramifiedOutsideMaximalField F S)) :
          AlgebraicClosure F) =
      ζbar ^ x.val.val := rfl
  have hg_comm : ((((unramifiedOutsideMk F S σ •
      (modPadicTateTwistEquivSClosureRoots F S hSℓ k x)).toMul :
        (↥(unramifiedOutsideMaximalField F S))ˣ) : ↥(unramifiedOutsideMaximalField F S)) :
            AlgebraicClosure F) =
      (galAut σ) (ζbar ^ x.val.val) := by
    rw [SClosureRootsAdd.coe_toMul_smul, ← hrhs_base, unramifiedOutsideMk_apply]
    exact (galAut σ).restrictNormal_commutes (unramifiedOutsideMaximalField F S) _
  rw [hlhs, hg_comm, map_pow, apply_primRootTower (ℓ := ℓ) k σ, ← pow_mul]
  have hval_smul : (unramifiedOutsideMk F S σ • x).val =
      (((localCyclotomicCharacter ℓ F σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow k) * x.val := by
    rw [ModPadicTateTwist.val_smul, zpow_one, unramifiedOutsideCyclotomicChar_mk]
  rw [hval_smul]
  have hmod : ((((localCyclotomicCharacter ℓ F σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow k).val *
      x.val.val) % ℓ ^ k =
      ((((localCyclotomicCharacter ℓ F σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow k) * x.val).val :=
    (ZMod.val_mul _ _).symm
  rw [← hmod]
  exact pow_mod_eq_pow_of_pow_eq_one hζbar.pow_eq_one _

/-- The prime-power Kummer short exact sequence
$0 \to \mu_{\ell^k}(F_S) \to U_S(F_S) \xrightarrow{\ell^k} U_S(F_S) \to 0$ of discrete
$G_{F, S}$-modules when `primesAboveSet F ℓ ⊆ S`. -/
@[expose]
def sClosureKummerShortExact {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (k : ℕ) :
    DiscreteShortExact (unramifiedOutsideGaloisGroup F S)
      (SClosureRootsAdd F S (ℓ ^ k)) (SClosureUnitsAdd F S) (SClosureUnitsAdd F S) where
  incl :=
    { toFun := fun ζ ↦ ⟨⟨ζ.toMul, rootsOfUnity_le_sClosureUnits (pow_pos hℓ.out.pos k) ζ.toMul⟩⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  proj :=
    { toFun := fun u ↦ (ℓ ^ k) • u
      map_zero' := smul_zero (ℓ ^ k)
      map_add' := smul_add (ℓ ^ k) }
  incl_equivariant _ _ := rfl
  proj_equivariant g u := (smul_comm g (ℓ ^ k) u).symm
  incl_injective _ _ h := SClosureRootsAdd.ext <| Subtype.ext <|
    congrArg (fun z : SClosureUnitsAdd F S ↦ (z.toMul : (↥(unramifiedOutsideMaximalField F S))ˣ)) h
  proj_surjective u := by
    obtain ⟨w, hw⟩ := exists_pow_eq_sClosureUnits hSℓ k u.toMul
    refine ⟨⟨w⟩, ?_⟩
    change (ℓ ^ k) • (⟨w⟩ : SClosureUnitsAdd F S) = u
    exact SClosureUnitsAdd.ext (by rw [SClosureUnitsAdd.toMul_nsmul, hw])
  exact u := by
    change (ℓ ^ k) • u = 0 ↔ ∃ ζ : SClosureRootsAdd F S (ℓ ^ k), _ = u
    constructor
    · intro hu
      have hpow : (u.toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) ^ ℓ ^ k = 1 := by
        have h1 := congrArg SClosureUnitsAdd.toMul hu
        rw [SClosureUnitsAdd.toMul_nsmul, SClosureUnitsAdd.toMul_zero] at h1
        exact congrArg (Subtype.val : ↥(sClosureUnits F S) →
            (↥(unramifiedOutsideMaximalField F S))ˣ) h1
      exact ⟨⟨⟨u.toMul.1, (mem_rootsOfUnity (ℓ ^ k) u.toMul.1).mpr hpow⟩⟩,
        SClosureUnitsAdd.ext (Subtype.ext rfl)⟩
    · rintro ⟨ζ, rfl⟩
      ext1
      apply Subtype.ext
      rw [SClosureUnitsAdd.toMul_nsmul]
      exact (mem_rootsOfUnity (ℓ ^ k) ζ.toMul.1).mp ζ.toMul.2

/-- Evaluating `(sClosureKummerShortExact F S hSℓ k).proj` multiplies by `ℓ ^ k`. -/
@[scoped simp]
theorem sClosureKummerShortExact_proj_apply {ℓ : ℕ} [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (k : ℕ) (u : SClosureUnitsAdd F S) :
    (sClosureKummerShortExact F S hSℓ k).proj u = (ℓ ^ k) • u :=
  rfl

/-- The discrete outside-$S$ valuation quotient module $Q_S(F) = F_S^\times / U_S(F_S)$. -/
@[scoped ext]
structure sClosureQuotient (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Type u where
  /-- Underlying multiplicative coset in $F_S^\times / U_S(F_S)$. -/
  toQuot : (↥(unramifiedOutsideMaximalField F S))ˣ ⧸ sClosureUnits F S

namespace sClosureQuotient

variable {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}

/-- Additive commutative group structure on `sClosureQuotient F S`. -/
scoped instance instAddCommGroup : AddCommGroup (sClosureQuotient F S) :=
  Equiv.addCommGroup
    ⟨fun x ↦ Additive.ofMul x.toQuot, fun x ↦ ⟨Additive.toMul x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[scoped simp] theorem toQuot_zero : (0 : sClosureQuotient F S).toQuot = 1 := rfl

@[scoped simp]
theorem toQuot_add (x y : sClosureQuotient F S) : (x + y).toQuot = x.toQuot * y.toQuot := rfl

@[scoped simp] theorem toQuot_neg (x : sClosureQuotient F S) : (-x).toQuot = x.toQuot⁻¹ := rfl

/-- Discrete topology on `sClosureQuotient F S`. -/
scoped instance instTopologicalSpace : TopologicalSpace (sClosureQuotient F S) := ⊥

scoped instance instDiscreteTopology : DiscreteTopology (sClosureQuotient F S) := ⟨rfl⟩

scoped instance instIsTopologicalAddGroup : IsTopologicalAddGroup (sClosureQuotient F S) := ⟨⟩

omit [NumberField F] in
/-- Quotient action homomorphism on $F_S^\times / U_S(F_S)$. -/
@[expose]
def smulQuot (g : unramifiedOutsideGaloisGroup F S) :
    (↥(unramifiedOutsideMaximalField F S))ˣ ⧸ sClosureUnits F S →*
        (↥(unramifiedOutsideMaximalField F S))ˣ ⧸ sClosureUnits F S :=
  QuotientGroup.map (sClosureUnits F S) (sClosureUnits F S)
    (MulDistribMulAction.toMonoidHom (↥(unramifiedOutsideMaximalField F S))ˣ g)
    (fun _ hu ↦ smul_mem_sClosureUnits g hu)

/-- Quotient Galois action on `sClosureQuotient F S`. -/
scoped instance instSMul : SMul (unramifiedOutsideGaloisGroup F S) (sClosureQuotient F S) where
  smul g x := ⟨smulQuot g x.toQuot⟩

@[scoped simp]
theorem toQuot_smul (g : unramifiedOutsideGaloisGroup F S) (x : sClosureQuotient F S) :
    (g • x).toQuot = smulQuot g x.toQuot := rfl

/-- Distributive multiplicative action of $G_{F, S}$ on `sClosureQuotient F S`. -/
scoped instance instDistribMulAction :
    DistribMulAction (unramifiedOutsideGaloisGroup F S) (sClosureQuotient F S) where
  one_smul x := sClosureQuotient.ext <| by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.toQuot
    have hmk : ∀ γ : unramifiedOutsideGaloisGroup F S, ∀ v :
        (↥(unramifiedOutsideMaximalField F S))ˣ,
        smulQuot γ (QuotientGroup.mk v) = QuotientGroup.mk (γ • v) := fun _ _ ↦ rfl
    rw [toQuot_smul, ← hu, hmk, one_smul]
  mul_smul g h x := sClosureQuotient.ext <| by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.toQuot
    have hmk : ∀ γ : unramifiedOutsideGaloisGroup F S, ∀ v :
        (↥(unramifiedOutsideMaximalField F S))ˣ,
        smulQuot γ (QuotientGroup.mk v) = QuotientGroup.mk (γ • v) := fun _ _ ↦ rfl
    rw [toQuot_smul, toQuot_smul, toQuot_smul, ← hu, hmk, hmk, hmk, mul_smul]
  smul_zero g := sClosureQuotient.ext (map_one (smulQuot g))
  smul_add g x y := sClosureQuotient.ext (map_mul (smulQuot g) x.toQuot y.toQuot)

omit [NumberField F] in
@[scoped simp]
theorem smulQuot_mk (g : unramifiedOutsideGaloisGroup F S) (u :
    (↥(unramifiedOutsideMaximalField F S))ˣ) :
    smulQuot g (QuotientGroup.mk u) = QuotientGroup.mk (g • u) := rfl

theorem toQuot_smul_mk (g : unramifiedOutsideGaloisGroup F S) (u :
    (↥(unramifiedOutsideMaximalField F S))ˣ) :
    (g • (⟨QuotientGroup.mk u⟩ : sClosureQuotient F S)).toQuot = QuotientGroup.mk (g • u) :=
  QuotientGroup.map_mk (sClosureUnits F S) (sClosureUnits F S)
    (MulDistribMulAction.toMonoidHom (↥(unramifiedOutsideMaximalField F S))ˣ g)
    (fun _ hu ↦ smul_mem_sClosureUnits g hu) u

scoped instance instContinuousSMul :
    ContinuousSMul (unramifiedOutsideGaloisGroup F S) (sClosureQuotient F S) :=
  continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.toQuot
    have hint : IsIntegral F ((u : (↥(unramifiedOutsideMaximalField F S))ˣ) :
        ↥(unramifiedOutsideMaximalField F S)) :=
      Algebra.IsIntegral.isIntegral (R := F) _
    refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer _ u) (fun g hg ↦ ?_)
      ((u : (↥(unramifiedOutsideMaximalField F S))ˣ).stabilizer_isOpen_of_isIntegral hint)
    rw [MulAction.mem_stabilizer_iff] at hg ⊢
    have hx_eq : x = ⟨QuotientGroup.mk u⟩ := sClosureQuotient.ext hu.symm
    rw [hx_eq]
    ext1
    rw [toQuot_smul_mk, hg]

end sClosureQuotient

attribute [scoped instance] sClosureQuotient.instAddCommGroup
  sClosureQuotient.instTopologicalSpace sClosureQuotient.instDiscreteTopology
  sClosureQuotient.instIsTopologicalAddGroup sClosureQuotient.instSMul
  sClosureQuotient.instDistribMulAction sClosureQuotient.instContinuousSMul
attribute [scoped simp] sClosureQuotient.toQuot_zero sClosureQuotient.toQuot_add
  sClosureQuotient.toQuot_neg sClosureQuotient.toQuot_smul sClosureQuotient.smulQuot_mk

/-- The short exact sequence $0 \to U_S(F_S) \to F_S^\times \to Q_S(F) \to 0$ of discrete
$G_{F, S}$-modules. -/
@[expose]
def sClosureQuotientShortExact (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    DiscreteShortExact (unramifiedOutsideGaloisGroup F S)
      (SClosureUnitsAdd F S) (SClosureFieldUnitsAdd F S) (sClosureQuotient F S) where
  incl :=
    { toFun := fun u ↦ ⟨u.toMul.1⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  proj :=
    { toFun := fun u ↦ ⟨QuotientGroup.mk u.toMul⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  incl_equivariant _ _ := rfl
  proj_equivariant g u := sClosureQuotient.ext (sClosureQuotient.toQuot_smul_mk g u.toMul).symm
  incl_injective _ _ h := SClosureUnitsAdd.ext <| Subtype.ext <|
    congrArg SClosureFieldUnitsAdd.toMul h
  proj_surjective q := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective q.toQuot
    exact ⟨⟨u⟩, sClosureQuotient.ext hu⟩
  exact u := by
    change (⟨QuotientGroup.mk u.toMul⟩ : sClosureQuotient F S) = 0 ↔
      ∃ w : SClosureUnitsAdd F S, _ = u
    constructor
    · intro hu
      have hmem : u.toMul ∈ sClosureUnits F S :=
        (QuotientGroup.eq_one_iff u.toMul).mp (congrArg sClosureQuotient.toQuot hu)
      exact ⟨⟨⟨u.toMul, hmem⟩⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      ext1
      exact (QuotientGroup.eq_one_iff w.toMul.1).mpr w.toMul.2

end PaperLib.NumberTheory.Iwasawa
