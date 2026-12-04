module

public import PaperLib.RepresentationTheory.QuasiSplitUnitaryEndoscopy.FieldConjugacyDescent
public import PaperLib.RepresentationTheory.QuasiSplitUnitaryEndoscopy.SelfReciprocalRealization
public import PaperLib.RepresentationTheory.QuasiSplitUnitaryEndoscopy.TwistedNormMap

import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Stable Twisted Norm Bijection for $U_{E/F}(n)$

This module establishes the regular semisimple norm correspondence and stable conjugacy bijection
between twisted $\theta$-conjugacy classes in $\mathrm{GL}_n(E)$ and stable conjugacy classes in
the quasi-split unitary group $U_{E/F}(n)(F)$, under standard Lean axioms.

## Main declarations

* **Section 1 (Étale Hilbert 90 for quadratic involutions)**:
  `UnitaryEndoscopy.field_involution_hilbert90`,
  `UnitaryEndoscopy.pi_field_involution_hilbert90`,
  `UnitaryEndoscopy.etale_quadratic_hilbert90`.
* **Section 2 (Surjectivity of $N_2$ on strongly regular semisimple elements)**:
  `UnitaryEndoscopy.minpoly_eq_charpoly_of_separable`,
  `UnitaryEndoscopy.exists_delta_twistedNorm_eq_of_mem_quasiSplitUnitaryGroup`.
* **Section 3 (Realization of separable $\sigma$-self-reciprocal polynomials in $U_{E/F}(n)(F)$)**:
  `UnitaryEndoscopy.exists_unitary_charpoly_eq`.
* **Section 4 (Stable twisted norm bijection and witnesses)**:
  `UnitaryEndoscopy.IsRegularSemisimpleDelta`,
  `UnitaryEndoscopy.IsRegularSemisimpleUnitary`,
  `UnitaryEndoscopy.stableThetaConjSetoid`,
  `UnitaryEndoscopy.stableUnitaryConjSetoid`,
  `UnitaryEndoscopy.isStablyThetaConjugate_iff_charpoly_twistedNorm_eq`,
  `UnitaryEndoscopy.isStablyConjugateUnitary_iff_charpoly_eq`,
  `UnitaryEndoscopy.stableThetaNormEquivStableUnitary`,
  `UnitaryEndoscopy.charpoly_stableThetaNormEquivStableUnitary`,
  `UnitaryEndoscopy.twistedNormBijection_u1_u2_witness`.
-/

public section

open Matrix Polynomial
open scoped BigOperators

namespace UnitaryEndoscopy

/-! ### 1. Étale Hilbert 90 for Quadratic Involutions -/

section EtaleHilbert90

/-- **Field Hilbert 90 for involutions** (valid in all characteristics, including characteristic
$2$): if $\tau \ne \mathrm{id}$ is an involutive ring automorphism of a field $K$ and
$u \in K^\times$ satisfies $u \tau(u) = 1$, then $u = \delta \tau(\delta)^{-1}$ for some
$\delta \in K^\times$. -/
theorem field_involution_hilbert90 {K : Type*} [Field K] (τ : K ≃+* K)
    (hτ : Function.Involutive τ) (hne : τ ≠ RingEquiv.refl K) {u : Kˣ}
    (hu : (u : K) * τ (u : K) = 1) :
    ∃ δ : Kˣ, (δ : K) * (τ (δ : K))⁻¹ = (u : K) := by
  by_cases hu1 : (u : K) = -1
  · have ha : ∃ a : K, τ a ≠ a := by
      by_contra h
      push Not at h
      exact hne (RingEquiv.ext h)
    rcases ha with ⟨a, ha⟩
    let d : K := a - τ a
    have hd : d ≠ 0 := sub_ne_zero.mpr ha.symm
    have hτd : τ d = -d := by
      dsimp only [d]
      rw [map_sub, hτ a]
      ring
    refine ⟨Units.mk0 d hd, ?_⟩
    rw [Units.val_mk0, hτd, inv_neg, mul_neg, mul_inv_cancel₀ hd, hu1]
  · let d : K := (u : K) + 1
    have hd : d ≠ 0 := fun h ↦ hu1 (eq_neg_of_add_eq_zero_left h)
    have hτu : τ (u : K) = (u : K)⁻¹ := eq_inv_of_mul_eq_one_right hu
    have hτd : τ d = (u : K)⁻¹ * d := by
      dsimp only [d]
      rw [map_add, map_one, hτu]
      have hu0 : (u : K) ≠ 0 := u.ne_zero
      field_simp [hu0]
      ring
    refine ⟨Units.mk0 d hd, ?_⟩
    rw [Units.val_mk0, hτd, mul_inv, inv_inv, mul_left_comm, mul_inv_cancel₀ hd, mul_one]

/-- **Product-of-fields Hilbert 90 for quadratic involutions**: for any finite product of fields
$R = \prod_{i \in \iota} K_i$ equipped with a ring involution $\tau$ extending $\sigma \ne 1$ on an
embedded field $E \hookrightarrow R$, every $u \in R^\times$ with $u \tau(u) = 1$ has the form
$\delta \tau(\delta)^{-1}$ for some $\delta \in R^\times$. -/
theorem pi_field_involution_hilbert90 {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) [Finite ι] (K : ι → Type*) [∀ i, Field (K i)]
    (τ : (∀ i, K i) ≃+* (∀ i, K i)) (hτ : Function.Involutive τ)
    (φ : E →+* (∀ i, K i)) (hφ : ∀ e : E, τ (φ e) = φ (σ e))
    {u : (∀ i, K i)ˣ} (hu : u * Units.map τ.toMonoidHom u = 1) :
    ∃ δ : (∀ i, K i)ˣ, δ * (Units.map τ.toMonoidHom δ)⁻¹ = u := by
  classical
  let e : ι → (∀ j, K j) := fun i ↦ Pi.single i (1 : K i)
  have he_ne : ∀ i : ι, e i ≠ 0 := fun i h ↦ by
    have h1 := congrFun h i
    simp [e] at h1
  have he_idem : ∀ i : ι, e i * e i = e i := fun i ↦ by
    ext j
    by_cases hji : j = i
    · subst hji; simp [e]
    · simp [e, hji]
  have hτ_zero_or_one : ∀ i j : ι, τ (e i) j = 0 ∨ τ (e i) j = 1 := fun i j ↦ by
    have hsq : τ (e i) j * τ (e i) j = τ (e i) j := by
      have h := congrFun (congrArg τ (he_idem i)) j
      simpa [map_mul] using h
    by_cases hj : τ (e i) j = 0
    · exact Or.inl hj
    · right
      exact mul_left_cancel₀ hj (by simpa [mul_one] using hsq)
  have hex : ∀ i : ι, ∃! j : ι, τ (e i) j ≠ 0 := by
    intro i
    have hne : τ (e i) ≠ 0 := fun h ↦ by
      have h0 : e i = 0 := by simpa [hτ (e i)] using congrArg τ h
      exact he_ne i h0
    obtain ⟨j, hj⟩ : ∃ j, τ (e i) j ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    refine ⟨j, hj, fun k hk ↦ ?_⟩
    by_contra hkj
    have h1 : τ (e i) j = 1 := (hτ_zero_or_one i j).resolve_left hj
    have h2 : τ (e i) k = 1 := (hτ_zero_or_one i k).resolve_left hk
    have hmul_j : e j * τ (e i) = e j := by
      ext m
      by_cases hm : m = j
      · subst hm; simp [e, h1]
      · simp [e, hm]
    have hmul_k : e k * τ (e i) = e k := by
      ext m
      by_cases hm : m = k
      · subst hm; simp [e, h2]
      · simp [e, hm]
    have hτj_supp : ∀ m ≠ i, τ (e j) m = 0 := fun m hm ↦ by
      have h := congrFun (congrArg τ hmul_j) m
      rw [map_mul, hτ] at h
      simpa [e, hm] using h.symm
    have hτk_supp : ∀ m ≠ i, τ (e k) m = 0 := fun m hm ↦ by
      have h := congrFun (congrArg τ hmul_k) m
      rw [map_mul, hτ] at h
      simpa [e, hm] using h.symm
    have hτji : τ (e j) i = 1 := by
      have hne_j : τ (e j) ≠ 0 := fun h ↦
        he_ne j (by simpa [hτ (e j)] using congrArg τ h)
      have hne_ji : τ (e j) i ≠ 0 := fun h0 ↦
        hne_j (funext fun m ↦ if hm : m = i then hm ▸ h0 else hτj_supp m hm)
      exact (hτ_zero_or_one j i).resolve_left hne_ji
    have hτki : τ (e k) i = 1 := by
      have hne_k : τ (e k) ≠ 0 := fun h ↦
        he_ne k (by simpa [hτ (e k)] using congrArg τ h)
      have hne_ki : τ (e k) i ≠ 0 := fun h0 ↦
        hne_k (funext fun m ↦ if hm : m = i then hm ▸ h0 else hτk_supp m hm)
      exact (hτ_zero_or_one k i).resolve_left hne_ki
    have hejk : e k * e j = 0 := by
      ext m
      by_cases hmk : m = k
      · subst hmk; simp [e, hkj]
      · simp [e, hmk]
    have hcontr : (1 : K i) = 0 := by
      have h := congrFun (congrArg τ hejk) i
      rw [map_mul, map_zero] at h
      simpa [hτki, hτji] using h.symm
    exact one_ne_zero hcontr
  let π : ι → ι := fun i ↦ (hex i).choose
  have hπ_ne : ∀ i : ι, τ (e i) (π i) ≠ 0 := fun i ↦ (hex i).choose_spec.1
  have hπ_uniq : ∀ i j : ι, τ (e i) j ≠ 0 → j = π i := fun i j hj ↦
    (hex i).choose_spec.2 j hj
  have hτ_e : ∀ i : ι, τ (e i) = e (π i) := fun i ↦ by
    ext j
    by_cases hj : j = π i
    · subst hj
      simp [e, (hτ_zero_or_one i (π i)).resolve_left (hπ_ne i)]
    · have h0 : τ (e i) j = 0 := by
        by_contra hnz
        exact hj (hπ_uniq i j hnz)
      simp [e, hj, h0]
  have hπ_invol : ∀ i : ι, π (π i) = i := fun i ↦ by
    have h : e (π (π i)) = e i := by
      rw [← hτ_e, ← hτ_e, hτ]
    have hval := congrFun h i
    by_contra hne
    simp [e, hne] at hval
  have hτ_single : ∀ (i : ι) (a : K i),
      τ (Pi.single i a) = Pi.single (π i) ((τ (Pi.single i a)) (π i)) := by
    intro i a
    have hmul : Pi.single i a = Pi.single i a * e i := by
      ext m
      by_cases hm : m = i
      · subst hm; simp [e]
      · simp [e, hm]
    have hm := congrArg τ hmul
    rw [map_mul, hτ_e] at hm
    ext j
    by_cases hj : j = π i
    · subst hj; simp
    · have hjk := congrFun hm j
      simp only [Pi.mul_apply, e, Pi.single_eq_of_ne hj, mul_zero] at hjk
      simp [hj, hjk]
  have hτ_eval : ∀ (i : ι) (x : ∀ j, K j),
      (τ x) (π i) = (τ (Pi.single i (x i))) (π i) := by
    intro i x
    have hmul : x * e i = Pi.single i (x i) := by
      ext m
      by_cases hm : m = i
      · subst hm; simp [e]
      · simp [e, hm]
    have hm := congrFun (congrArg τ hmul) (π i)
    rw [map_mul, hτ_e] at hm
    simpa [e] using hm
  have hself : ∀ i : ι, π i = i →
      ∃ d : (K i)ˣ, (d : K i) * (τ (Pi.single i (d : K i)) i)⁻¹ = (u.1 i) := by
    intro i hi
    let τi : K i ≃+* K i :=
      { toFun := fun a ↦ (τ (Pi.single i a)) i
        invFun := fun a ↦ (τ (Pi.single i a)) i
        left_inv := fun a ↦ by
          have hs := hτ_single i a
          rw [hi] at hs
          have h := congrFun (congrArg τ hs) i
          rw [hτ, Pi.single_eq_same] at h
          exact h.symm
        right_inv := fun a ↦ by
          have hs := hτ_single i a
          rw [hi] at hs
          have h := congrFun (congrArg τ hs) i
          rw [hτ, Pi.single_eq_same] at h
          exact h.symm
        map_mul' := fun a b ↦ by
          have hm : Pi.single i (a * b) = Pi.single i a * Pi.single i b := by
            ext m
            by_cases hmi : m = i
            · subst hmi; simp
            · simp [hmi]
          rw [hm, map_mul]; rfl
        map_add' := fun a b ↦ by
          rw [Pi.single_add, map_add]; rfl }
    have hτi_invol : Function.Involutive τi := fun a ↦ τi.left_inv a
    have hτi_ne : τi ≠ RingEquiv.refl (K i) := by
      have hθ : ∃ θ : E, σ θ ≠ θ := by
        by_contra h
        push Not at h
        exact hσ (AlgEquiv.ext h)
      rcases hθ with ⟨θ, hθ⟩
      let φi : E →+* K i := (Pi.evalRingHom K i).comp φ
      have hne_val : φ (σ θ) i ≠ φ θ i := fun heq ↦
        hθ (φi.injective heq)
      intro hid
      have h1 : τi (φ θ i) = φ θ i := congrArg (fun f ↦ f (φ θ i)) hid
      have h2 : τi (φ θ i) = (τ (φ θ)) i := by
        change (τ (Pi.single i (φ θ i))) i = _
        have heq := hτ_eval i (φ θ)
        rw [hi] at heq
        exact heq.symm
      rw [h2, hφ] at h1
      exact hne_val h1
    have hui_unit : IsUnit (u.1 i) :=
      (Units.map (Pi.evalRingHom K i).toMonoidHom u).isUnit
    let ui : (K i)ˣ := hui_unit.unit
    have hui_val : (ui : K i) = u.1 i := rfl
    have hui_norm : (ui : K i) * τi (ui : K i) = 1 := by
      rw [hui_val]
      have h2 : τi (u.1 i) = (τ u.1) i := by
        change (τ (Pi.single i (u.1 i))) i = _
        have heq := hτ_eval i u.1
        rw [hi] at heq
        exact heq.symm
      rw [h2]
      have hu1 := congrFun (congrArg Units.val hu) i
      simpa using hu1
    exact field_involution_hilbert90 τi hτi_invol hτi_ne hui_norm
  obtain ⟨m, ⟨idx⟩⟩ := Finite.exists_equiv_fin ι
  have hchoice : ∀ i : ι, ∃ d : (K i)ˣ,
      (π i = i → (d : K i) * (τ (Pi.single i (d : K i)) i)⁻¹ = u.1 i) ∧
      ((idx i).1 < (idx (π i)).1 → (d : K i) = u.1 i) ∧
      ((idx (π i)).1 < (idx i).1 → (d : K i) = 1) := by
    intro i
    by_cases hpi : π i = i
    · obtain ⟨d, hd⟩ := hself i hpi
      refine ⟨d, fun _ ↦ hd, fun hlt ↦ ?_, fun hlt ↦ ?_⟩ <;>
        exact absurd hlt (by simp [hpi])
    · rcases lt_trichotomy (idx i).1 (idx (π i)).1 with hlt | heq | hgt
      · have hui : IsUnit (u.1 i) :=
          (Units.map (Pi.evalRingHom K i).toMonoidHom u).isUnit
        refine ⟨hui.unit, fun h ↦ absurd h hpi, fun _ ↦ rfl, fun h ↦ absurd h (Nat.lt_asymm hlt)⟩
      · exact absurd (idx.injective (Fin.ext heq)) (Ne.symm hpi)
      · refine ⟨1, fun h ↦ absurd h hpi, fun h ↦ absurd h (Nat.lt_asymm hgt), fun _ ↦ rfl⟩
  let δUnits : ∀ i : ι, (K i)ˣ := fun i ↦ (hchoice i).choose
  let δ : (∀ i, K i)ˣ :=
    { val := fun i ↦ (δUnits i : K i)
      inv := fun i ↦ ((δUnits i)⁻¹ : (K i)ˣ)
      val_inv := funext fun i ↦ (δUnits i).mul_inv
      inv_val := funext fun i ↦ (δUnits i).inv_mul }
  refine ⟨δ, ?_⟩
  apply Units.ext
  ext j
  rw [Units.val_mul, Pi.mul_apply, Units.val_inv_eq_inv_val, Pi.inv_apply]
  change (δ.1 j) * ((τ δ.1) j)⁻¹ = u.1 j
  generalize hi : π j = i
  have hij : π i = j := by rw [← hi, hπ_invol j]
  subst hij
  rw [hτ_eval i δ.1]
  have hspec_pi := (hchoice (π i)).choose_spec
  have hspec_i := (hchoice i).choose_spec
  by_cases hpi : π i = i
  · have hs : ∀ {k : ι}, k = i → Pi.single i (δ.1 i) = Pi.single k (δ.1 k) := by
      rintro k rfl; rfl
    rw [hs hpi]
    exact hspec_pi.1 (by rw [hpi, hpi])
  · rcases lt_trichotomy (idx (π i)).1 (idx i).1 with hlt | heq | hgt
    · have hlt' : (idx (π i)).1 < (idx (π (π i))).1 := by rw [hi]; exact hlt
      have h1 : δ.1 (π i) = u.1 (π i) := hspec_pi.2.1 hlt'
      have h2 : δ.1 i = 1 := hspec_i.2.2 hlt
      have hτ1 : (τ (Pi.single i (1 : K i))) (π i) = 1 := by
        have h := congrFun (hτ_e i) (π i)
        simpa [e] using h
      rw [h1, h2, hτ1, inv_one, mul_one]
    · exact absurd (idx.injective (Fin.ext heq)) hpi
    · have hgt' : (idx (π (π i))).1 < (idx (π i)).1 := by rw [hi]; exact hgt
      have h1 : δ.1 (π i) = 1 := hspec_pi.2.2 hgt'
      have h2 : δ.1 i = u.1 i := hspec_i.2.1 hgt
      rw [h1, one_mul, h2, ← hτ_eval i u.1]
      have hu_prod : u.1 (π i) * (τ u.1) (π i) = 1 := congrFun (congrArg Units.val hu) (π i)
      rw [eq_inv_of_mul_eq_one_right hu_prod, inv_inv]

/-- **Étale Hilbert 90**: for any commutative $E$-algebra $S$ isomorphic to $E[X]/(P)$ with
$P \in E[X]$ separable, and any ring involution $\tau$ on $S$ restricting to $\sigma \ne 1$ on $E$,
every unit $u \in S^\times$ with $u \tau(u) = 1$ equals $\delta \tau(\delta)^{-1}$ for some
$\delta \in S^\times$. -/
theorem etale_quadratic_hilbert90 {F E S : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) [CommRing S] [Algebra E S]
    {P : E[X]} (hP_sep : P.Separable)
    (eS : S ≃ₐ[E] (E[X] ⧸ Ideal.span ({P} : Set E[X])))
    (τ : S ≃+* S) (hτ : Function.Involutive τ)
    (hτ_alg : ∀ c : E, τ (algebraMap E S c) = algebraMap E S (σ c))
    {u : Sˣ} (hu : u * Units.map τ.toMonoidHom u = 1) :
    ∃ δ : Sˣ, δ * (Units.map τ.toMonoidHom δ)⁻¹ = u := by
  have hP_ne : P ≠ 0 := hP_sep.ne_zero
  have hP_sq : Squarefree P := hP_sep.squarefree
  have : Finite P.Factors := Polynomial.Factors.finite hP_ne
  have : ∀ p : P.Factors, (Ideal.span ({(p : E[X])} : Set E[X])).IsMaximal := fun p ↦
    PrincipalIdealRing.isMaximal_of_irreducible p.irreducible
  let : ∀ p : P.Factors, Field (E[X] ⧸ Ideal.span ({(p : E[X])} : Set E[X])) := fun p ↦
    Ideal.Quotient.field (Ideal.span ({(p : E[X])} : Set E[X]))
  have hspan : Ideal.span ({P} : Set E[X]) =
      ⨅ p : P.Factors, Ideal.span ({(p : E[X])} : Set E[X]) :=
    Polynomial.Factors.span_eq_iInf_span hP_sq
  have hcop : Pairwise (Function.onFun IsCoprime
      fun p : P.Factors ↦ Ideal.span ({(p : E[X])} : Set E[X])) := fun p q hpq ↦
    Polynomial.Factors.isCoprime_span hpq
  let crt : (E[X] ⧸ Ideal.span ({P} : Set E[X])) ≃+*
      (∀ p : P.Factors, E[X] ⧸ Ideal.span ({(p : E[X])} : Set E[X])) :=
    (Ideal.quotEquivOfEq hspan).trans (Ideal.quotientInfRingEquivPiQuotient _ hcop)
  let eTot : S ≃+* (∀ p : P.Factors, E[X] ⧸ Ideal.span ({(p : E[X])} : Set E[X])) :=
    eS.toRingEquiv.trans crt
  let τ' : (∀ p : P.Factors, E[X] ⧸ Ideal.span ({(p : E[X])} : Set E[X])) ≃+*
      (∀ p : P.Factors, E[X] ⧸ Ideal.span ({(p : E[X])} : Set E[X])) :=
    eTot.symm.trans (τ.trans eTot)
  have hτ' : Function.Involutive τ' := fun x ↦ by
    simp [τ', hτ (eTot.symm x)]
  let φ : E →+* (∀ p : P.Factors, E[X] ⧸ Ideal.span ({(p : E[X])} : Set E[X])) :=
    eTot.toRingHom.comp (algebraMap E S)
  have hφ : ∀ e : E, τ' (φ e) = φ (σ e) := fun e ↦ by
    simp [τ', φ, hτ_alg]
  let u' := Units.map eTot.toRingHom.toMonoidHom u
  have hu' : u' * Units.map τ'.toMonoidHom u' = 1 := by
    apply Units.ext
    have hτ'u : ((Units.map τ'.toMonoidHom u' : (∀ p : P.Factors,
        E[X] ⧸ Ideal.span ({(p : E[X])} : Set E[X]))ˣ) : ∀ p : P.Factors, _) =
        eTot (τ u.1) := by
      simp [u', τ']
    have hprod := congrArg eTot (congrArg Units.val hu)
    rw [Units.val_mul, Units.val_one, map_mul, map_one] at hprod
    rw [Units.val_mul, Units.val_one, hτ'u]
    exact hprod
  obtain ⟨δ', hδ'⟩ := pi_field_involution_hilbert90 σ hσ
    (fun p : P.Factors ↦ E[X] ⧸ Ideal.span ({(p : E[X])} : Set E[X])) τ' hτ' φ hφ hu'
  refine ⟨Units.map eTot.symm.toRingHom.toMonoidHom δ', ?_⟩
  let eU := Units.mapEquiv eTot.symm.toMulEquiv
  have heU_τ : eU (Units.map τ'.toMonoidHom δ') =
      Units.map τ.toMonoidHom (Units.map eTot.symm.toRingHom.toMonoidHom δ') := by
    apply Units.ext
    simp [eU, τ']
  have heU_u : eU u' = u := by
    apply Units.ext
    simp [eU, u']
  have hmap := congrArg eU hδ'
  rw [map_mul, map_inv, heU_τ, heU_u] at hmap
  exact hmap

end EtaleHilbert90

/-! ### 2. Surjectivity of $N_2$ on Strongly Regular Semisimple Elements of $U_{E/F}(n)(F)$ -/

section SurjectivityOnRegular

private def hermitianAdj {E : Type*} [CommRing E] (σ : E →+* E) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) E) : Matrix (Fin n) (Fin n) E :=
  pinnedAntidiagMatrix E n * (M.map σ)ᵀ *
    (((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)

private lemma hermitianAdj_one {E : Type*} [CommRing E] (σ : E →+* E) (n : ℕ) :
    hermitianAdj σ n 1 = 1 := by
  simp only [hermitianAdj, Matrix.map_one σ (map_zero σ) (map_one σ), Matrix.transpose_one,
    Matrix.mul_one]
  rw [← coe_pinnedAntidiagGL, ← Units.val_mul, mul_inv_cancel, Units.val_one]

private lemma hermitianAdj_add {E : Type*} [CommRing E] (σ : E →+* E) (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) E) :
    hermitianAdj σ n (A + B) = hermitianAdj σ n A + hermitianAdj σ n B := by
  have hm : ((A + B).map σ)ᵀ = (A.map σ)ᵀ + (B.map σ)ᵀ := by ext i j; simp
  rw [hermitianAdj, hermitianAdj, hermitianAdj, hm, Matrix.mul_add, Matrix.add_mul]

private lemma hermitianAdj_mul {E : Type*} [CommRing E] (σ : E →+* E) (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) E) :
    hermitianAdj σ n (A * B) = hermitianAdj σ n B * hermitianAdj σ n A := by
  simp only [hermitianAdj, Matrix.map_mul, Matrix.transpose_mul]
  have hid : (((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *
      pinnedAntidiagMatrix E n = 1 := by
    rw [← coe_pinnedAntidiagGL, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc pinnedAntidiagMatrix E n * ((B.map σ)ᵀ * (A.map σ)ᵀ) *
        (((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)
      = pinnedAntidiagMatrix E n * (B.map σ)ᵀ *
          ((((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *
            pinnedAntidiagMatrix E n) * (A.map σ)ᵀ *
          (((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) := by
          simp only [hid, Matrix.mul_one, Matrix.mul_assoc]
    _ = (pinnedAntidiagMatrix E n * (B.map σ)ᵀ *
          (((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) *
          (pinnedAntidiagMatrix E n * (A.map σ)ᵀ *
          (((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) := by
          simp only [Matrix.mul_assoc]

private lemma hermitianAdj_smul {E : Type*} [CommRing E] (σ : E →+* E) (n : ℕ)
    (c : E) (M : Matrix (Fin n) (Fin n) E) :
    hermitianAdj σ n (c • M) = σ c • hermitianAdj σ n M := by
  have hm : (c • M).map σ = σ c • M.map σ := by ext i j; simp
  rw [hermitianAdj, hm, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
  rfl

private lemma hermitianAdj_involutive {E : Type*} [CommRing E] {σ : E →+* E}
    (hσ : Function.Involutive σ) (n : ℕ) (M : Matrix (Fin n) (Fin n) E) :
    hermitianAdj σ n (hermitianAdj σ n M) = M := by
  let Φ := pinnedAntidiagMatrix E n
  let Φi := (((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)
  have hΦm : Φ.map σ = Φ := pinnedAntidiagMatrix_map E n σ
  have hΦim : Φi.map σ = Φi := by
    dsimp only [Φi]
    rw [coe_pinnedAntidiagGL_inv]
    ext i j
    by_cases hij : j = Fin.rev i <;> simp [hij]
  have hΦT : Φᵀ = Φi := by
    dsimp only [Φ, Φi]
    rw [pinnedAntidiagMatrix_transpose, coe_pinnedAntidiagGL_inv]
  have hΦiT : Φiᵀ = Φ := by
    dsimp only [Φ, Φi]
    rw [coe_pinnedAntidiagGL_inv, Matrix.transpose_smul, pinnedAntidiagMatrix_transpose,
      smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  have hMT : ((M.map σ)ᵀ.map σ)ᵀ = M := by
    ext i j; simp [hσ (M i j)]
  have hΦsq : Φ * Φ = (-1 : E) ^ (n - 1) • (1 : Matrix (Fin n) (Fin n) E) :=
    pinnedAntidiagMatrix_mul_self E n
  have hΦisq : Φi * Φi = (-1 : E) ^ (n - 1) • (1 : Matrix (Fin n) (Fin n) E) := by
    dsimp only [Φi]
    rw [coe_pinnedAntidiagGL_inv, Matrix.smul_mul, Matrix.mul_smul, hΦsq, smul_smul,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  change Φ * ((Φ * (M.map σ)ᵀ * Φi).map σ)ᵀ * Φi = M
  rw [Matrix.map_mul, Matrix.map_mul, hΦm, hΦim, Matrix.transpose_mul, Matrix.transpose_mul,
    hΦT, hΦiT, hMT]
  calc Φ * (Φ * (M * Φi)) * Φi
      = (Φ * Φ) * M * (Φi * Φi) := by simp only [Matrix.mul_assoc]
    _ = ((-1 : E) ^ (n - 1) • (1 : Matrix (Fin n) (Fin n) E)) * M *
          ((-1 : E) ^ (n - 1) • (1 : Matrix (Fin n) (Fin n) E)) := by rw [hΦsq, hΦisq]
    _ = ((-1 : E) ^ (n - 1) * (-1 : E) ^ (n - 1)) • M := by
          simp [smul_smul]
    _ = M := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

private lemma hermitianAdj_gl_eq_pinnedTheta_inv {E : Type*} [CommRing E] (σ : E →+* E)
    (n : ℕ) (g : GL (Fin n) E) :
    hermitianAdj σ n (g : Matrix (Fin n) (Fin n) E) =
      (((pinnedTheta σ n g)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) := by
  have hinv : (pinnedTheta σ n g)⁻¹ =
      pinnedAntidiagGL E n * BruhatTits.sigmaTransposeGL σ g * (pinnedAntidiagGL E n)⁻¹ := by
    rw [pinnedTheta_def]; group
  rw [hinv, Units.val_mul, Units.val_mul, coe_pinnedAntidiagGL, BruhatTits.coe_sigmaTransposeGL]
  rfl

/-- Minimal polynomial equals characteristic polynomial whenever the characteristic polynomial of
$M \in M_n(E)$ is separable. -/
theorem minpoly_eq_charpoly_of_separable {E : Type*} [Field E] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) E} (hsep : M.charpoly.Separable) :
    minpoly E M = M.charpoly := by
  classical
  let Q : E[X] := minpoly E M
  have hQ_int : IsIntegral E M := Algebra.IsIntegral.isIntegral M
  have hQ_mon : Q.Monic := minpoly.monic hQ_int
  have hQ_ne : Q ≠ 0 := hQ_mon.ne_zero
  have hdvd : Q ∣ M.charpoly := minpoly.dvd E M (Matrix.aeval_self_charpoly M)
  let K := AlgebraicClosure E
  let ι : E →+* K := algebraMap E K
  have haeval_vec : ∀ (f : K[X]) (r : K) (v : Fin n → K),
      (M.map ι) *ᵥ v = r • v → (Polynomial.aeval (M.map ι) f) *ᵥ v = (f.eval r) • v := by
    intro f r v hv
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, Matrix.add_mulVec, Polynomial.eval_add, add_smul]
      rw [hp, hq]
    | monomial k a =>
      have hpow : ∀ m : ℕ, ((M.map ι) ^ m) *ᵥ v = (r ^ m) • v := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, hv, smul_smul,
            ← pow_succ]
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.smul_mulVec, hpow k, smul_smul, Polynomial.eval_monomial]
  have hroots : ∀ r ∈ (M.charpoly.map ι).roots, r ∈ (Q.map ι).roots := by
    intro r hr
    have hP0 : (M.map ι).charpoly.IsRoot r := by
      rw [Matrix.charpoly_map]
      exact (Polynomial.mem_roots (Polynomial.map_ne_zero hsep.ne_zero)).mp hr
    have hdet0 : (Matrix.scalar (Fin n) r - M.map ι).det = 0 := by
      rw [← Matrix.eval_charpoly]
      exact hP0
    obtain ⟨v, hv0, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hmul : (M.map ι) *ᵥ v = r • v := by
      have hsc : Matrix.scalar (Fin n) r = r • (1 : Matrix (Fin n) (Fin n) K) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hsc, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_ker
      exact hv_ker.symm
    have haev : Polynomial.aeval (M.map ι) (Q.map ι) = 0 := by
      rw [← matrix_aeval_map ι M Q, minpoly.aeval E M, Matrix.map_zero _ (map_zero ι)]
    have hzero : ((Q.map ι).eval r) • v = 0 := by
      rw [← haeval_vec (Q.map ι) r v hmul, haev, Matrix.zero_mulVec]
    have hev0 : (Q.map ι).eval r = 0 := (smul_eq_zero.mp hzero).resolve_right hv0
    exact (Polynomial.mem_roots (Polynomial.map_ne_zero hQ_ne)).mpr hev0
  have hsplit : (M.charpoly.map ι).Splits := IsAlgClosed.splits (M.charpoly.map ι)
  have hnodup : (M.charpoly.map ι).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hsub : (M.charpoly.map ι).roots.toFinset ⊆ (Q.map ι).roots.toFinset := fun r hr ↦
    Multiset.mem_toFinset.mpr (hroots r (Multiset.mem_toFinset.mp hr))
  have hdeg_le : M.charpoly.natDegree ≤ Q.natDegree := by
    have h1 : (M.charpoly.map ι).roots.toFinset.card = M.charpoly.natDegree := by
      rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots,
        Polynomial.natDegree_map_eq_of_injective ι.injective]
    have h2 : (Q.map ι).roots.toFinset.card ≤ Q.natDegree := by
      calc (Q.map ι).roots.toFinset.card
          ≤ (Q.map ι).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Q.map ι).natDegree := Polynomial.card_roots' _
        _ = Q.natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective Q
    exact h1 ▸ (Finset.card_le_card hsub).trans h2
  rcases hdvd with ⟨R, hR⟩
  have hR_mon : R.Monic := by
    have hmul : (Q * R).Monic := hR ▸ Matrix.charpoly_monic M
    exact hQ_mon.of_mul_monic_left hmul
  have hR_deg : R.natDegree = 0 := by
    have hadd : M.charpoly.natDegree = Q.natDegree + R.natDegree := by
      rw [hR, Polynomial.natDegree_mul hQ_ne hR_mon.ne_zero]
    omega
  have hR1 : R = 1 := Polynomial.eq_one_of_monic_natDegree_zero hR_mon hR_deg
  rw [hR, hR1, mul_one]

/-- **Surjectivity of $N_2$ on strongly regular semisimple elements**: for any quadratic extension
$E / F$ with $\sigma \ne 1$, every $\gamma \in U_{E/F}(n)(F)$ with separable characteristic
polynomial equals $N_2(\delta) = \delta \cdot \theta(\delta)$ for some $\delta \in
\mathrm{GL}_n(E)$.
-/
theorem exists_delta_twistedNorm_eq_of_mem_quasiSplitUnitaryGroup (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    {γ : GL (Fin n) E} (hγ : γ ∈ quasiSplitUnitaryGroup σ.toRingHom n)
    (hsep : (γ : Matrix (Fin n) (Fin n) E).charpoly.Separable) :
    ∃ δ : GL (Fin n) E, pinnedTwistedNorm σ.toRingHom n δ = γ := by
  have hσσ : Function.Involutive σ := fun e ↦
    DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) e
  let P : E[X] := (γ : Matrix (Fin n) (Fin n) E).charpoly
  let ev : E[X] →ₐ[E] Matrix (Fin n) (Fin n) E := Polynomial.aeval (γ : Matrix (Fin n) (Fin n) E)
  let S := ev.range
  have hcomm : ∀ x y : S, x * y = y * x := by
    rintro ⟨_, f, rfl⟩ ⟨_, g, rfl⟩
    apply Subtype.ext
    change ev f * ev g = ev g * ev f
    rw [← map_mul, ← map_mul, mul_comm f g]
  let : CommRing S :=
    { (inferInstance : Ring S) with mul_comm := hcomm }
  have hsurj : Function.Surjective ev.rangeRestrict := fun ⟨x, hx⟩ ↦ by
    obtain ⟨f, hf⟩ := hx
    exact ⟨f, Subtype.ext hf⟩
  let qEquiv : (E[X] ⧸ RingHom.ker ev.rangeRestrict) ≃ₐ[E] S :=
    Ideal.quotientKerAlgEquivOfSurjective hsurj
  have hker : RingHom.ker ev.rangeRestrict = Ideal.span ({P} : Set E[X]) := by
    ext f
    simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
    have hiff : ev.rangeRestrict f = 0 ↔ ev f = 0 := by
      constructor
      · intro h; exact congrArg Subtype.val h
      · intro h; exact Subtype.ext h
    rw [hiff, ← minpoly.dvd_iff (A := E) (x := (γ : Matrix (Fin n) (Fin n) E)),
      minpoly_eq_charpoly_of_separable hsep]
  let eS_ring : S ≃+* (E[X] ⧸ Ideal.span ({P} : Set E[X])) :=
    qEquiv.symm.toRingEquiv.trans (Ideal.quotEquivOfEq hker)
  let eS : S ≃ₐ[E] (E[X] ⧸ Ideal.span ({P} : Set E[X])) :=
    { eS_ring with
      commutes' := fun c ↦ by
        change (Ideal.quotEquivOfEq hker) (qEquiv.symm (algebraMap E S c)) =
          algebraMap E (E[X] ⧸ Ideal.span ({P} : Set E[X])) c
        rw [AlgEquiv.commutes]
        rfl }
  have hP0 : P.coeff 0 ≠ 0 :=
    (charpoly_isSigmaSelfReciprocal_of_mem_quasiSplitUnitaryGroup hγ).2.2.1
  have hγ_inv_mem : ((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) ∈ S := by
    refine ⟨-C (P.coeff 0)⁻¹ * P.divX, ?_⟩
    have hch : ev P = 0 := Matrix.aeval_self_charpoly (γ : Matrix (Fin n) (Fin n) E)
    have hdiv : P = X * P.divX + C (P.coeff 0) := by
      simp
    have hmul : (γ : Matrix (Fin n) (Fin n) E) * ev P.divX =
      -(P.coeff 0 • (1 : Matrix (Fin n) (Fin n) E)) := by
      have h0 : ev (X * P.divX + C (P.coeff 0)) = 0 := hdiv ▸ hch
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hmul1 : (γ : Matrix (Fin n) (Fin n) E) * ev (-C (P.coeff 0)⁻¹ * P.divX) = 1 := by
      rw [map_mul, map_neg, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_smul, hmul,
        smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hP0, one_smul]
    calc ev (-C (P.coeff 0)⁻¹ * P.divX)
        = (((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) * (γ : Matrix (Fin n) (Fin n) E)) *
            ev (-C (P.coeff 0)⁻¹ * P.divX) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = ((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *
            ((γ : Matrix (Fin n) (Fin n) E) * ev (-C (P.coeff 0)⁻¹ * P.divX)) :=
              Matrix.mul_assoc _ _ _
      _ = ((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) := by rw [hmul1, Matrix.mul_one]
  have hγ_mem : (γ : Matrix (Fin n) (Fin n) E) ∈ S := ⟨X, Polynomial.aeval_X _⟩
  let γS_inv : S := ⟨((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E), hγ_inv_mem⟩
  let γS : S := ⟨(γ : Matrix (Fin n) (Fin n) E), hγ_mem⟩
  have hpow_inv_mem : ∀ m : ℕ, (((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) ^ m) ∈ S :=
    fun m ↦ pow_mem hγ_inv_mem m
  have hadj_mem : ∀ A ∈ S, hermitianAdj σ.toRingHom n A ∈ S := by
    rintro _ ⟨f, rfl⟩
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, hermitianAdj_add]
      exact add_mem hp hq
    | monomial k a =>
      change hermitianAdj σ.toRingHom n (ev (Polynomial.monomial k a)) ∈ S
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        hermitianAdj_smul]
      have hpow_adj : ∀ m : ℕ, hermitianAdj σ.toRingHom n ((γ : Matrix (Fin n) (Fin n) E) ^ m) =
          ((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) ^ m := fun m ↦ by
        induction m with
        | zero => simp [hermitianAdj_one]
        | succ m ihm =>
          rw [pow_succ, hermitianAdj_mul, ihm]
          have hγ_adj : hermitianAdj σ.toRingHom n (γ : Matrix (Fin n) (Fin n) E) =
              ((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) := by
            rw [hermitianAdj_gl_eq_pinnedTheta_inv,
              (mem_quasiSplitUnitaryGroup_iff_pinnedTheta_eq σ.toRingHom n γ).mp hγ]
          rw [hγ_adj, ← pow_succ']
      rw [hpow_adj k]
      exact Subalgebra.smul_mem S (hpow_inv_mem k) _
  let τ : S ≃+* S :=
    { toFun := fun x ↦ ⟨hermitianAdj σ.toRingHom n x.1, hadj_mem x.1 x.2⟩
      invFun := fun x ↦ ⟨hermitianAdj σ.toRingHom n x.1, hadj_mem x.1 x.2⟩
      left_inv := fun x ↦ Subtype.ext (hermitianAdj_involutive hσσ n x.1)
      right_inv := fun x ↦ Subtype.ext (hermitianAdj_involutive hσσ n x.1)
      map_mul' := fun x y ↦ Subtype.ext (by
        change hermitianAdj σ.toRingHom n (x.1 * y.1) =
          hermitianAdj σ.toRingHom n x.1 * hermitianAdj σ.toRingHom n y.1
        rw [hermitianAdj_mul]
        exact congrArg Subtype.val (hcomm ⟨_, hadj_mem y.1 y.2⟩ ⟨_, hadj_mem x.1 x.2⟩))
      map_add' := fun x y ↦ Subtype.ext (hermitianAdj_add σ.toRingHom n x.1 y.1) }
  have hτ : Function.Involutive τ := fun x ↦ τ.left_inv x
  have hτ_alg : ∀ c : E, τ (algebraMap E S c) = algebraMap E S (σ c) := fun c ↦ by
    apply Subtype.ext
    change hermitianAdj σ.toRingHom n (algebraMap E (Matrix (Fin n) (Fin n) E) c) =
      algebraMap E (Matrix (Fin n) (Fin n) E) (σ c)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      hermitianAdj_smul, hermitianAdj_one]
    rfl
  let u : Sˣ :=
    { val := γS
      inv := γS_inv
      val_inv := Subtype.ext (by
        change (γ : Matrix (Fin n) (Fin n) E) *
          ((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
      inv_val := Subtype.ext (by
        change ((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *
          (γ : Matrix (Fin n) (Fin n) E) = 1
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) }
  have hu : u * Units.map τ.toMonoidHom u = 1 := by
    apply Units.ext
    apply Subtype.ext
    change (γ : Matrix (Fin n) (Fin n) E) * hermitianAdj σ.toRingHom n γ.1 = 1
    rw [hermitianAdj_gl_eq_pinnedTheta_inv,
      (mem_quasiSplitUnitaryGroup_iff_pinnedTheta_eq σ.toRingHom n γ).mp hγ,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
  obtain ⟨δS, hδS⟩ := etale_quadratic_hilbert90 σ hσ hsep eS τ hτ hτ_alg hu
  let δ : GL (Fin n) E :=
    { val := (δS : S).1
      inv := ((δS⁻¹ : Sˣ) : S).1
      val_inv := congrArg (fun x : S ↦ x.1) δS.mul_inv
      inv_val := congrArg (fun x : S ↦ x.1) δS.inv_mul }
  refine ⟨δ, ?_⟩
  apply Units.ext
  have hθ_inv : (((pinnedTheta σ.toRingHom n δ)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
      (τ (δS : S)).1 := by
    rw [← hermitianAdj_gl_eq_pinnedTheta_inv]
    rfl
  have hθ_eq : (pinnedTheta σ.toRingHom n δ : Matrix (Fin n) (Fin n) E) =
      (((Units.map τ.toMonoidHom δS)⁻¹ : Sˣ) : S).1 := by
    have hmul1 : (((Units.map τ.toMonoidHom δS)⁻¹ : Sˣ) : S).1 * (τ (δS : S)).1 = 1 :=
      congrArg (fun x : S ↦ x.1) (Units.inv_mul (Units.map τ.toMonoidHom δS))
    calc (pinnedTheta σ.toRingHom n δ : Matrix (Fin n) (Fin n) E)
        = (pinnedTheta σ.toRingHom n δ : Matrix (Fin n) (Fin n) E) *
            ((((Units.map τ.toMonoidHom δS)⁻¹ : Sˣ) : S).1 * (τ (δS : S)).1) := by
          rw [hmul1, Matrix.mul_one]
      _ = ((pinnedTheta σ.toRingHom n δ : Matrix (Fin n) (Fin n) E) *
            (((pinnedTheta σ.toRingHom n δ)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) *
            (((Units.map τ.toMonoidHom δS)⁻¹ : Sˣ) : S).1 := by
          rw [← hθ_inv, Matrix.mul_assoc]
          congr 1
          rw [hθ_inv]
          exact congrArg (fun x : S ↦ x.1)
            (hcomm ((Units.map τ.toMonoidHom δS)⁻¹ : Sˣ).1 (τ (δS : S)))
      _ = (((Units.map τ.toMonoidHom δS)⁻¹ : Sˣ) : S).1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  rw [pinnedTwistedNorm_def, Units.val_mul, hθ_eq]
  exact congrArg (fun x : S ↦ x.1) (congrArg Units.val hδS)

end SurjectivityOnRegular

/-! ### 3. Realization of Separable $\sigma$-Self-Reciprocal Polynomials in $U_{E/F}(n)(F)$ -/

section Realization

private lemma oddQuasiSplitHermitian_eq_of_val_eq {E : Type*} [Field E] {σ : E →+* E} {k : ℕ}
    {a b : E} (ha : σ a = a) (ha0 : a ≠ 0) (hb : σ b = b) (hb0 : b ≠ 0) (hab : a = b) :
    oddQuasiSplitHermitian E σ k a ha ha0 = oddQuasiSplitHermitian E σ k b hb hb0 := by
  subst hab
  rfl

private lemma exists_unitary_odd_scale_from_one {E : Type*} [Field E] {σ : E →+* E}
    (k : ℕ) (s : Eˣ) (hs : σ (s : E) = (s : E))
    {γ : GL (Fin (2 * k + 1)) E}
    (hγ : γ ∈ BruhatTits.unitaryGroup σ
      (oddQuasiSplitHermitian E σ k 1 (map_one _) one_ne_zero).mat) :
    ∃ γ' ∈ BruhatTits.unitaryGroup σ
        (oddQuasiSplitHermitian E σ k (s : E) hs s.ne_zero).mat,
      (γ' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) E).charpoly =
        (γ : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) E).charpoly := by
  let H_left : NondegHermitianMatrix σ (2 * k) :=
    { mat := (s : E) • (splitHyperbolicHermitian E σ k).mat
      hermitian := by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
          map_mul, hs]
        congr 1
        exact congrFun (congrFun (splitHyperbolicHermitian E σ k).hermitian i) j
      det_ne_zero := by
        rw [Matrix.det_smul, Fintype.card_fin]
        exact mul_ne_zero (pow_ne_zero _ s.ne_zero) (splitHyperbolicHermitian E σ k).det_ne_zero }
  let H_right : NondegHermitianMatrix σ 1 := diag1Hermitian σ (s : E) hs s.ne_zero
  let H_scaled : NondegHermitianMatrix σ (2 * k + 1) := blockDiagHermitian H_left H_right
  have hH_scaled :
      H_scaled.mat = (s : E) • (oddQuasiSplitHermitian E σ k 1 (map_one _) one_ne_zero).mat := by
    ext i j
    rw [blockDiagHermitian_mat, oddQuasiSplitHermitian_mat, blockDiagHermitian_mat]
    rcases finSumFinEquiv.surjective i with ⟨x | x, rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨y | y, rfl⟩ <;>
      simp [H_left, H_right]
  have hγ_scaled : γ ∈ BruhatTits.unitaryGroup σ H_scaled.mat := by
    rw [BruhatTits.mem_unitaryGroup_iff] at hγ ⊢
    rw [hH_scaled, Matrix.mul_smul, Matrix.smul_mul, hγ]
  have hcong : AreHermitianCongruent σ H_scaled
      (oddQuasiSplitHermitian E σ k (s : E) hs s.ne_zero) :=
    areHermitianCongruent_blockDiag (areHermitianCongruent_scale_split hs)
      ((equivalence_areHermitianCongruent σ 1).refl _)
  exact exists_unitary_of_areHermitianCongruent ((equivalence_areHermitianCongruent σ _).symm hcong)
    hγ_scaled

/-- **Realization in $U_{E/F}(n)(F)$**: over any separable quadratic field extension $E / F$ with
nontrivial automorphism $\sigma \ne 1$, every separable $\sigma$-self-reciprocal polynomial
$P \in E[X]$ of degree $n$ is the characteristic polynomial of an element
$\gamma \in U_{E/F}(n)(F)$. -/
theorem exists_unitary_charpoly_eq (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ} {P : E[X]}
    (hP : IsSigmaSelfReciprocal σ.toRingHom n P) (hPsep : P.Separable) :
    ∃ γ ∈ quasiSplitUnitaryGroup σ.toRingHom n,
      (γ : Matrix (Fin n) (Fin n) E).charpoly = P := by
  obtain ⟨τ, hτ⟩ := exists_skew_unit F E hσ
  rw [← unitaryGroup_scaledHermitianMatrix_eq n τ]
  have hnf := exists_unitary_charpoly_eq_normalForm F E hσ hP hPsep
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨γ₀, hγ₀_mem, hγ₀_char⟩ := hnf.1 k rfl
    obtain ⟨γ, hγ_mem, hγ_char⟩ :=
      exists_unitary_of_areHermitianCongruent (areHermitianCongruent_scaledHermitian_even F E k hτ)
        hγ₀_mem
    exact ⟨γ, hγ_mem, hγ_char.trans hγ₀_char⟩
  · obtain ⟨γ₀, hγ₀_mem, hγ₀_char⟩ := hnf.2 k rfl
    let d : E := (τ : E) ^ (2 * k) * (-1 : E) ^ k
    have hd : σ.toRingHom d = d := by
      dsimp only [d]
      change σ ((τ : E) ^ (2 * k) * (-1 : E) ^ k) = (τ : E) ^ (2 * k) * (-1 : E) ^ k
      rw [map_mul, map_pow, hτ, neg_pow, pow_mul, neg_one_sq, one_pow, one_mul, map_pow,
        map_neg, map_one]
    have hd0 : d ≠ 0 := mul_ne_zero (pow_ne_zero _ (Units.ne_zero τ)) (pow_ne_zero _ (by norm_num))
    let s : Eˣ := Units.mk0 d hd0
    have hs : σ.toRingHom (s : E) = (s : E) := hd
    obtain ⟨γ₁, hγ₁_mem, hγ₁_char⟩ := exists_unitary_odd_scale_from_one k s hs hγ₀_mem
    have hodd_eq := oddQuasiSplitHermitian_eq_of_val_eq (k := k) hs s.ne_zero hd hd0
      (Units.val_mk0 hd0)
    rw [hodd_eq] at hγ₁_mem
    obtain ⟨γ, hγ_mem, hγ_char⟩ :=
      exists_unitary_of_areHermitianCongruent (areHermitianCongruent_scaledHermitian_odd F E k hτ)
        hγ₁_mem
    exact ⟨γ, hγ_mem, hγ_char.trans (hγ₁_char.trans hγ₀_char)⟩

end Realization

/-! ### 4. Stable Twisted Norm Bijection and Concrete Witnesses -/

section StableBijection

/-- An element $\delta \in \mathrm{GL}_n(E)$ is *regular semisimple* (with respect to the twisted
norm $N_2$) if $N_2(\delta)$ is strongly regular semisimple, i.e., has separable characteristic
polynomial. -/
@[expose] def IsRegularSemisimpleDelta {E : Type*} [Field E] (σ : E →+* E) (n : ℕ)
    (δ : GL (Fin n) E) : Prop :=
  IsStronglyRegularSemisimple (pinnedTwistedNorm σ n δ : Matrix (Fin n) (Fin n) E)

/-- Definitional formula for `IsRegularSemisimpleDelta`. -/
theorem isRegularSemisimpleDelta_def {E : Type*} [Field E] (σ : E →+* E) (n : ℕ)
    (δ : GL (Fin n) E) :
    IsRegularSemisimpleDelta σ n δ =
      IsStronglyRegularSemisimple (pinnedTwistedNorm σ n δ : Matrix (Fin n) (Fin n) E) :=
  rfl

/-- Characterization of `IsRegularSemisimpleDelta`. -/
@[simp, grind =]
theorem isRegularSemisimpleDelta_iff {E : Type*} [Field E] (σ : E →+* E) (n : ℕ)
    (δ : GL (Fin n) E) :
    IsRegularSemisimpleDelta σ n δ ↔
      IsStronglyRegularSemisimple (pinnedTwistedNorm σ n δ : Matrix (Fin n) (Fin n) E) :=
  Iff.rfl

/-- An element $\gamma \in U_{E/F}(n)(F)$ is *regular semisimple* if its underlying matrix in
$M_n(E)$ is strongly regular semisimple (has separable characteristic polynomial). -/
@[expose] def IsRegularSemisimpleUnitary {E : Type*} [Field E] {σ : E →+* E} {n : ℕ}
    (γ : quasiSplitUnitaryGroup σ n) : Prop :=
  IsStronglyRegularSemisimple ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)

/-- Definitional formula for `IsRegularSemisimpleUnitary`. -/
theorem isRegularSemisimpleUnitary_def {E : Type*} [Field E] {σ : E →+* E} {n : ℕ}
    (γ : quasiSplitUnitaryGroup σ n) :
    IsRegularSemisimpleUnitary γ =
      IsStronglyRegularSemisimple ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) :=
  rfl

/-- Characterization of `IsRegularSemisimpleUnitary`. -/
@[simp, grind =]
theorem isRegularSemisimpleUnitary_iff {E : Type*} [Field E] {σ : E →+* E} {n : ℕ}
    (γ : quasiSplitUnitaryGroup σ n) :
    IsRegularSemisimpleUnitary γ ↔
      IsStronglyRegularSemisimple ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) :=
  Iff.rfl

/-- Setoid of stable $\theta$-conjugacy on regular semisimple elements of $\mathrm{GL}_n(E)$. -/
def stableThetaConjSetoid (F E : Type*) [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (n : ℕ) :
    Setoid {δ : GL (Fin n) E // IsRegularSemisimpleDelta σ.toRingHom n δ} where
  r δ₁ δ₂ := IsStablyThetaConjugate F E σ δ₁.1 δ₂.1
  iseqv :=
    { refl := fun δ ↦ (equivalence_isStablyThetaConjugate F E σ n).refl δ.1
      symm := fun h ↦ (equivalence_isStablyThetaConjugate F E σ n).symm h
      trans := fun h₁₂ h₂₃ ↦ (equivalence_isStablyThetaConjugate F E σ n).trans h₁₂ h₂₃ }

/-- Equivalence relation of `stableThetaConjSetoid` is `IsStablyThetaConjugate`. -/
@[simp]
theorem stableThetaConjSetoid_iff (F E : Type*) [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (n : ℕ)
    (δ₁ δ₂ : {δ : GL (Fin n) E // IsRegularSemisimpleDelta σ.toRingHom n δ}) :
    (stableThetaConjSetoid F E σ n).r δ₁ δ₂ ↔ IsStablyThetaConjugate F E σ δ₁.1 δ₂.1 := by
  unfold stableThetaConjSetoid; rfl

/-- Setoid of stable conjugacy on regular semisimple elements of $U_{E/F}(n)(F)$. -/
def stableUnitaryConjSetoid {E : Type*} [Field E] (σ : E →+* E) (n : ℕ) :
    Setoid {γ : quasiSplitUnitaryGroup σ n // IsRegularSemisimpleUnitary γ} where
  r γ₁ γ₂ := IsStablyConjugateUnitary γ₁.1 γ₂.1
  iseqv :=
    { refl := fun γ ↦ (equivalence_isStablyConjugateUnitary σ n).refl γ.1
      symm := fun h ↦ (equivalence_isStablyConjugateUnitary σ n).symm h
      trans := fun h₁₂ h₂₃ ↦ (equivalence_isStablyConjugateUnitary σ n).trans h₁₂ h₂₃ }

/-- Equivalence relation of `stableUnitaryConjSetoid` is `IsStablyConjugateUnitary`. -/
@[simp, grind =]
theorem stableUnitaryConjSetoid_iff {E : Type*} [Field E] (σ : E →+* E) (n : ℕ)
    (γ₁ γ₂ : {γ : quasiSplitUnitaryGroup σ n // IsRegularSemisimpleUnitary γ}) :
    (stableUnitaryConjSetoid σ n).r γ₁ γ₂ ↔ IsStablyConjugateUnitary γ₁.1 γ₂.1 := by
  unfold stableUnitaryConjSetoid; rfl

/-- Two elements $\delta_1, \delta_2 \in \mathrm{GL}_n(E)$ with $\delta_1$ regular semisimple are
stably $\theta$-conjugate if and only if $N_2(\delta_1)$ and $N_2(\delta_2)$ have the same
characteristic polynomial. -/
theorem isStablyThetaConjugate_iff_charpoly_twistedNorm_eq (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    {δ₁ δ₂ : GL (Fin n) E} (hδ₁ : IsRegularSemisimpleDelta σ.toRingHom n δ₁) :
    IsStablyThetaConjugate F E σ δ₁ δ₂ ↔
      (pinnedTwistedNorm σ.toRingHom n δ₁ : Matrix (Fin n) (Fin n) E).charpoly =
        (pinnedTwistedNorm σ.toRingHom n δ₂ : Matrix (Fin n) (Fin n) E).charpoly := by
  rw [isStablyThetaConjugate_iff_isConj_twistedNorm_algebraicClosure F E hσ,
    gl_isConj_iff_matrix_isConj]
  change IsConj
      ((pinnedTwistedNorm σ.toRingHom n δ₁ : Matrix (Fin n) (Fin n) E).map
        (algebraMap E (AlgebraicClosure E)))
      ((pinnedTwistedNorm σ.toRingHom n δ₂ : Matrix (Fin n) (Fin n) E).map
        (algebraMap E (AlgebraicClosure E))) ↔ _
  rw [isConj_map_iff_of_field (algebraMap E (AlgebraicClosure E))]
  exact isConj_iff_charpoly_eq_of_isStronglyRegularSemisimple hδ₁

/-- Two elements $\gamma_1, \gamma_2 \in U_{E/F}(n)(F)$ with $\gamma_1$ regular semisimple are
stably conjugate if and only if they have the same characteristic polynomial. -/
theorem isStablyConjugateUnitary_iff_charpoly_eq {E : Type*} [Field E] {σ : E →+* E} {n : ℕ}
    {γ₁ γ₂ : quasiSplitUnitaryGroup σ n} (hγ₁ : IsRegularSemisimpleUnitary γ₁) :
    IsStablyConjugateUnitary γ₁ γ₂ ↔
      ((γ₁ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly =
        ((γ₂ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly := by
  rw [isStablyConjugateUnitary_iff, gl_isConj_iff_matrix_isConj]
  change IsConj
      (((γ₁ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map (algebraMap E (AlgebraicClosure E)))
      (((γ₂ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map
        (algebraMap E (AlgebraicClosure E))) ↔ _
  rw [isConj_map_iff_of_field (algebraMap E (AlgebraicClosure E))]
  exact isConj_iff_charpoly_eq_of_isStronglyRegularSemisimple hγ₁

private noncomputable def unitaryRepOfDelta {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    (δ : {δ : GL (Fin n) E // IsRegularSemisimpleDelta σ.toRingHom n δ}) :
    {γ : quasiSplitUnitaryGroup σ.toRingHom n // IsRegularSemisimpleUnitary γ} :=
  let hσσ : Function.Involutive σ.toRingHom := fun e ↦
    DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) e
  let hssr := charpoly_twistedNorm_isSigmaSelfReciprocal hσσ δ.1
  let hsep : ((pinnedTwistedNorm σ.toRingHom n δ.1 : GL (Fin n) E) :
      Matrix (Fin n) (Fin n) E).charpoly.Separable :=
    (isStronglyRegularSemisimple_iff _).mp ((isRegularSemisimpleDelta_iff _ _ _).mp δ.2)
  let hex := exists_unitary_charpoly_eq F E hσ hssr hsep
  ⟨⟨hex.choose, hex.choose_spec.1⟩, by
    rw [isRegularSemisimpleUnitary_iff, isStronglyRegularSemisimple_iff, hex.choose_spec.2]
    exact hsep⟩

private lemma charpoly_unitaryRepOfDelta {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    (δ : {δ : GL (Fin n) E // IsRegularSemisimpleDelta σ.toRingHom n δ}) :
    (((unitaryRepOfDelta hσ δ).1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly =
      (pinnedTwistedNorm σ.toRingHom n δ.1 : Matrix (Fin n) (Fin n) E).charpoly := by
  let hσσ : Function.Involutive σ.toRingHom := fun e ↦
    DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) e
  let hssr := charpoly_twistedNorm_isSigmaSelfReciprocal hσσ δ.1
  let hsep : ((pinnedTwistedNorm σ.toRingHom n δ.1 : GL (Fin n) E) :
      Matrix (Fin n) (Fin n) E).charpoly.Separable :=
    (isStronglyRegularSemisimple_iff _).mp ((isRegularSemisimpleDelta_iff _ _ _).mp δ.2)
  exact (exists_unitary_charpoly_eq F E hσ hssr hsep).choose_spec.2

private noncomputable def deltaRepOfUnitary {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    (γ : {γ : quasiSplitUnitaryGroup σ.toRingHom n // IsRegularSemisimpleUnitary γ}) :
    {δ : GL (Fin n) E // IsRegularSemisimpleDelta σ.toRingHom n δ} :=
  let hsep : ((γ.1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly.Separable :=
    (isStronglyRegularSemisimple_iff _).mp ((isRegularSemisimpleUnitary_iff _).mp γ.2)
  let hex := exists_delta_twistedNorm_eq_of_mem_quasiSplitUnitaryGroup F E hσ γ.1.2 hsep
  ⟨hex.choose, by
    rw [isRegularSemisimpleDelta_iff, hex.choose_spec]
    exact γ.2⟩

private lemma twistedNorm_deltaRepOfUnitary {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    (γ : {γ : quasiSplitUnitaryGroup σ.toRingHom n // IsRegularSemisimpleUnitary γ}) :
    pinnedTwistedNorm σ.toRingHom n (deltaRepOfUnitary hσ γ).1 = (γ.1 : GL (Fin n) E) := by
  let hsep : ((γ.1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly.Separable :=
    (isStronglyRegularSemisimple_iff _).mp ((isRegularSemisimpleUnitary_iff _).mp γ.2)
  exact (exists_delta_twistedNorm_eq_of_mem_quasiSplitUnitaryGroup F E hσ γ.1.2 hsep).choose_spec

/-- **Stable twisted norm bijection**: for any separable quadratic field extension $E / F$ with
nontrivial automorphism $\sigma \ne 1$, the twisted norm map $N_2(\delta) = \delta \theta(\delta)$
induces a canonical bijection between stable $\theta$-conjugacy classes of regular semisimple
elements in $\mathrm{GL}_n(E)$ and stable conjugacy classes of regular semisimple elements in
$U_{E/F}(n)(F)$. -/
noncomputable def stableThetaNormEquivStableUnitary (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (n : ℕ) :
    Quotient (stableThetaConjSetoid F E σ n) ≃
      Quotient (stableUnitaryConjSetoid σ.toRingHom n) where
  toFun := Quotient.lift (fun δ ↦ Quotient.mk _ (unitaryRepOfDelta hσ δ)) fun δ₁ δ₂ h ↦ by
    apply Quotient.sound
    change (stableUnitaryConjSetoid σ.toRingHom n).r _ _
    rw [stableUnitaryConjSetoid_iff,
      isStablyConjugateUnitary_iff_charpoly_eq (unitaryRepOfDelta hσ δ₁).2,
      charpoly_unitaryRepOfDelta hσ δ₁, charpoly_unitaryRepOfDelta hσ δ₂]
    exact (isStablyThetaConjugate_iff_charpoly_twistedNorm_eq F E hσ δ₁.2).mp h
  invFun := Quotient.lift (fun γ ↦ Quotient.mk _ (deltaRepOfUnitary hσ γ)) fun γ₁ γ₂ h ↦ by
    apply Quotient.sound
    change (stableThetaConjSetoid F E σ n).r _ _
    rw [stableThetaConjSetoid_iff,
      isStablyThetaConjugate_iff_charpoly_twistedNorm_eq F E hσ (deltaRepOfUnitary hσ γ₁).2,
      twistedNorm_deltaRepOfUnitary hσ γ₁, twistedNorm_deltaRepOfUnitary hσ γ₂]
    exact (isStablyConjugateUnitary_iff_charpoly_eq γ₁.2).mp h
  left_inv := Quotient.ind fun δ ↦ by
    apply Quotient.sound
    change (stableThetaConjSetoid F E σ n).r _ _
    rw [stableThetaConjSetoid_iff,
      isStablyThetaConjugate_iff_charpoly_twistedNorm_eq F E hσ
        (deltaRepOfUnitary hσ (unitaryRepOfDelta hσ δ)).2,
      twistedNorm_deltaRepOfUnitary hσ (unitaryRepOfDelta hσ δ),
      charpoly_unitaryRepOfDelta hσ δ]
  right_inv := Quotient.ind fun γ ↦ by
    apply Quotient.sound
    change (stableUnitaryConjSetoid σ.toRingHom n).r _ _
    rw [stableUnitaryConjSetoid_iff,
      isStablyConjugateUnitary_iff_charpoly_eq
        (unitaryRepOfDelta hσ (deltaRepOfUnitary hσ γ)).2,
      charpoly_unitaryRepOfDelta hσ (deltaRepOfUnitary hσ γ),
      twistedNorm_deltaRepOfUnitary hσ γ]

/-- **Characteristic-polynomial matching along the stable twisted norm bijection**: for regular
semisimple representatives $\delta \in \mathrm{GL}_n(E)$ and $\gamma \in U_{E/F}(n)(F)$,
$[\delta]$ maps to $[\gamma]$ under `stableThetaNormEquivStableUnitary` if and only if
$\gamma$ and $N_2(\delta)$ have identical characteristic polynomials. -/
theorem charpoly_stableThetaNormEquivStableUnitary (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    (δ : {δ : GL (Fin n) E // IsRegularSemisimpleDelta σ.toRingHom n δ})
    (γ : {γ : quasiSplitUnitaryGroup σ.toRingHom n // IsRegularSemisimpleUnitary γ}) :
    stableThetaNormEquivStableUnitary F E hσ n (Quotient.mk (stableThetaConjSetoid F E σ n) δ) =
        Quotient.mk (stableUnitaryConjSetoid σ.toRingHom n) γ ↔
      ((γ.1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly =
        (pinnedTwistedNorm σ.toRingHom n δ.1 : Matrix (Fin n) (Fin n) E).charpoly := by
  change Quotient.mk (stableUnitaryConjSetoid σ.toRingHom n) (unitaryRepOfDelta hσ δ) =
      Quotient.mk (stableUnitaryConjSetoid σ.toRingHom n) γ ↔ _
  rw [Quotient.eq, stableUnitaryConjSetoid_iff,
    isStablyConjugateUnitary_iff_charpoly_eq (unitaryRepOfDelta hσ δ).2,
    charpoly_unitaryRepOfDelta hσ δ, eq_comm]

private lemma pinnedTwistedNorm_eq_iff {E : Type*} [CommRing E] (σ : E →+* E) (n : ℕ)
    (δ γ : GL (Fin n) E) :
    pinnedTwistedNorm σ n δ = γ ↔
      δ * pinnedAntidiagGL E n = γ * pinnedAntidiagGL E n * BruhatTits.sigmaTransposeGL σ δ := by
  rw [pinnedTwistedNorm_def, ← eq_mul_inv_iff_mul_eq]
  have hinv : (pinnedTheta σ n δ)⁻¹ =
      pinnedAntidiagGL E n * BruhatTits.sigmaTransposeGL σ δ * (pinnedAntidiagGL E n)⁻¹ := by
    rw [pinnedTheta_def]
    group
  rw [hinv, ← mul_assoc, ← mul_inv_eq_iff_eq_mul, inv_inv]
  simp only [mul_assoc]

private lemma separable_mul_linear_of_ne {E : Type*} [Field E] {a b : E} (hab : a ≠ b) :
    ((X - C a) * (X - C b)).Separable := by
  refine (Polynomial.separable_X_sub_C).mul (Polynomial.separable_X_sub_C) ?_
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
      = C (b - a)⁻¹ * C (b - a) := by rw [map_sub]; ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hba, C_1]

/-- **Concrete $U(1)$ and $U(2)$ non-vacuity witness**: over $\mathbb{C}/\mathbb{R}$ with
complex conjugation:
1. For $n = 1$, $\delta_1 = (1 + i)$ maps to $\gamma_1 = (i) \in U_{E/F}(1)(\mathbb{R})$ via
   `stableThetaNormEquivStableUnitary`, distinct from $1$.
2. For $n = 2$, $\delta_2 = \begin{pmatrix} 3 + 2i & -i \\ i & 3 + 2i \end{pmatrix}$ has
   regular semisimple norm $\gamma_2 = N_2(\delta_2) \in U_{E/F}(2)(\mathbb{R})$ with distinct
   unit-circle eigenvalues $i$ and $(3 + 4i)/5$, matching $[\delta_2] \mapsto [\gamma_2]$ under
   `stableThetaNormEquivStableUnitary`, while $\delta_2' = \begin{pmatrix} 1 & 1 \\ -1 & 1
   \end{pmatrix}$ maps to $\gamma_2' = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ in a
   strictly distinct stable class. -/
theorem twistedNormBijection_u1_u2_witness :
    ∃ (hq : Algebra.IsQuadraticExtension ℝ ℂ) (hσ : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1)
      (δ₁ : GL (Fin 1) ℂ) (γ₁ : quasiSplitUnitaryGroup (starRingEnd ℂ) 1)
      (hδ₁ : IsRegularSemisimpleDelta (starRingEnd ℂ) 1 δ₁)
      (hγ₁ : IsRegularSemisimpleUnitary γ₁)
      (δ₂ δ₂' : GL (Fin 2) ℂ) (γ₂ γ₂' : quasiSplitUnitaryGroup (starRingEnd ℂ) 2)
      (hδ₂ : IsRegularSemisimpleDelta (starRingEnd ℂ) 2 δ₂)
      (hγ₂ : IsRegularSemisimpleUnitary γ₂)
      (hδ₂' : IsRegularSemisimpleDelta (starRingEnd ℂ) 2 δ₂')
      (hγ₂' : IsRegularSemisimpleUnitary γ₂'),
      let : Algebra.IsQuadraticExtension ℝ ℂ := hq
      (δ₁ : Matrix (Fin 1) (Fin 1) ℂ) = !![1 + Complex.I] ∧
      ((γ₁ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) = !![Complex.I] ∧
      pinnedTwistedNorm (starRingEnd ℂ) 1 δ₁ = (γ₁ : GL (Fin 1) ℂ) ∧
      stableThetaNormEquivStableUnitary ℝ ℂ hσ 1
          (Quotient.mk (stableThetaConjSetoid ℝ ℂ Complex.conjAe 1) ⟨δ₁, hδ₁⟩) =
        Quotient.mk (stableUnitaryConjSetoid (starRingEnd ℂ) 1) ⟨γ₁, hγ₁⟩ ∧
      ¬ IsStablyThetaConjugate ℝ ℂ Complex.conjAe δ₁ 1 ∧
      (δ₂ : Matrix (Fin 2) (Fin 2) ℂ) =
        !![3 + 2 * Complex.I, -Complex.I; Complex.I, 3 + 2 * Complex.I] ∧
      ((γ₂ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        !![(3 + 9 * Complex.I) / 10, (-1 - 3 * Complex.I) / 10;
          (1 + 3 * Complex.I) / 10, (3 + 9 * Complex.I) / 10] ∧
      pinnedTwistedNorm (starRingEnd ℂ) 2 δ₂ = (γ₂ : GL (Fin 2) ℂ) ∧
      ((γ₂ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
        (X - C Complex.I) * (X - C ((3 + 4 * Complex.I) / 5)) ∧
      star Complex.I * Complex.I = 1 ∧
      star ((3 + 4 * Complex.I) / 5) * ((3 + 4 * Complex.I) / 5) = 1 ∧
      stableThetaNormEquivStableUnitary ℝ ℂ hσ 2
          (Quotient.mk (stableThetaConjSetoid ℝ ℂ Complex.conjAe 2) ⟨δ₂, hδ₂⟩) =
        Quotient.mk (stableUnitaryConjSetoid (starRingEnd ℂ) 2) ⟨γ₂, hγ₂⟩ ∧
      (δ₂' : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; -1, 1] ∧
      ((γ₂' : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, 0] ∧
      pinnedTwistedNorm (starRingEnd ℂ) 2 δ₂' = (γ₂' : GL (Fin 2) ℂ) ∧
      Quotient.mk (stableThetaConjSetoid ℝ ℂ Complex.conjAe 2) ⟨δ₂, hδ₂⟩ ≠
        Quotient.mk (stableThetaConjSetoid ℝ ℂ Complex.conjAe 2) ⟨δ₂', hδ₂'⟩ ∧
      Quotient.mk (stableUnitaryConjSetoid (starRingEnd ℂ) 2) ⟨γ₂, hγ₂⟩ ≠
        Quotient.mk (stableUnitaryConjSetoid (starRingEnd ℂ) 2) ⟨γ₂', hγ₂'⟩ := by
  let hq : Algebra.IsQuadraticExtension ℝ ℂ :=
    ⟨by simpa using Module.finrank_eq_card_basis Complex.basisOneI⟩
  let : Algebra.IsQuadraticExtension ℝ ℂ := hq
  have hσ : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := fun h ↦ by
    have hI := congrArg (fun f : ℂ ≃ₐ[ℝ] ℂ ↦ f Complex.I) h
    simp only [Complex.conjAe_coe, Complex.conj_I, AlgEquiv.one_apply] at hI
    have him := congrArg Complex.im hI
    simp at him
    linarith
  let δ₁_mat : Matrix (Fin 1) (Fin 1) ℂ := !![1 + Complex.I]
  have hδ₁_det : IsUnit δ₁_mat.det := by
    rw [Matrix.det_fin_one]
    refine Ne.isUnit fun h0 ↦ ?_
    have him := congrArg Complex.im h0
    simp [δ₁_mat] at him
  let δ₁ : GL (Fin 1) ℂ := ((Matrix.isUnit_iff_isUnit_det δ₁_mat).mpr hδ₁_det).unit
  let γ₁_mat : Matrix (Fin 1) (Fin 1) ℂ := !![Complex.I]
  have hγ₁_det : IsUnit γ₁_mat.det := by
    rw [Matrix.det_fin_one]
    exact Complex.I_ne_zero.isUnit
  let γ₁_gl : GL (Fin 1) ℂ := ((Matrix.isUnit_iff_isUnit_det γ₁_mat).mpr hγ₁_det).unit
  have hγ₁_mem : γ₁_gl ∈ quasiSplitUnitaryGroup Complex.conjAe.toRingHom 1 := by
    rw [mem_quasiSplitUnitaryGroup_iff]
    ext i j
    fin_cases i; fin_cases j
    change ((γ₁_mat.map (starRingEnd ℂ))ᵀ * pinnedAntidiagMatrix ℂ 1 * γ₁_mat) 0 0 =
      pinnedAntidiagMatrix ℂ 1 0 0
    simp [γ₁_mat, Matrix.mul_apply]
  let γ₁ : quasiSplitUnitaryGroup Complex.conjAe.toRingHom 1 := ⟨γ₁_gl, hγ₁_mem⟩
  have hnorm₁ : pinnedTwistedNorm Complex.conjAe.toRingHom 1 δ₁ = (γ₁ : GL (Fin 1) ℂ) := by
    rw [pinnedTwistedNorm_eq_iff]
    apply Units.ext
    ext i j
    fin_cases i; fin_cases j
    change (δ₁_mat * pinnedAntidiagMatrix ℂ 1) 0 0 =
      (γ₁_mat * pinnedAntidiagMatrix ℂ 1 * (δ₁_mat.map (starRingEnd ℂ))ᵀ) 0 0
    simp [δ₁_mat, γ₁_mat, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hγ₁_char : ((γ₁ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).charpoly = X - C Complex.I := by
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
    rfl
  have hγ₁_srs : IsRegularSemisimpleUnitary γ₁ := by
    rw [isRegularSemisimpleUnitary_iff, isStronglyRegularSemisimple_iff, hγ₁_char]
    exact Polynomial.separable_X_sub_C
  have hδ₁_srs : IsRegularSemisimpleDelta Complex.conjAe.toRingHom 1 δ₁ := by
    rw [isRegularSemisimpleDelta_iff, hnorm₁]
    exact hγ₁_srs
  have hbij₁ :
      stableThetaNormEquivStableUnitary ℝ ℂ hσ 1
          (Quotient.mk (stableThetaConjSetoid ℝ ℂ Complex.conjAe 1) ⟨δ₁, hδ₁_srs⟩) =
        Quotient.mk (stableUnitaryConjSetoid Complex.conjAe.toRingHom 1) ⟨γ₁, hγ₁_srs⟩ := by
    refine (charpoly_stableThetaNormEquivStableUnitary ℝ ℂ hσ ⟨δ₁, hδ₁_srs⟩ ⟨γ₁, hγ₁_srs⟩).mpr ?_
    rw [hnorm₁]
  have hne₁ : ¬ IsStablyThetaConjugate ℝ ℂ Complex.conjAe δ₁ 1 := by
    intro h
    have hch := (isStablyThetaConjugate_iff_charpoly_twistedNorm_eq ℝ ℂ hσ hδ₁_srs).mp h
    rw [hnorm₁, pinnedTwistedNorm_def, map_one, mul_one, Units.val_one] at hch
    have hev := congrArg (Polynomial.eval (1 : ℂ)) hch
    rw [hγ₁_char, Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq] at hev
    simp only [Matrix.one_apply_eq, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self] at hev
    have him := congrArg Complex.im hev
    simp at him
  let δ₂_mat : Matrix (Fin 2) (Fin 2) ℂ :=
    !![3 + 2 * Complex.I, -Complex.I; Complex.I, 3 + 2 * Complex.I]
  have hδ₂_det : IsUnit δ₂_mat.det := by
    rw [Matrix.det_fin_two]
    refine Ne.isUnit fun h0 ↦ ?_
    have hval : (3 + 2 * Complex.I) * (3 + 2 * Complex.I) - (-Complex.I) * Complex.I =
        4 + 12 * Complex.I := by
      ring_nf
      simp [Complex.I_sq]
      ring
    have hsimp : δ₂_mat 0 0 * δ₂_mat 1 1 - δ₂_mat 0 1 * δ₂_mat 1 0 = 4 + 12 * Complex.I := by
      simpa [δ₂_mat] using hval
    rw [hsimp] at h0
    have him := congrArg Complex.im h0
    simp at him
  let δ₂ : GL (Fin 2) ℂ := ((Matrix.isUnit_iff_isUnit_det δ₂_mat).mpr hδ₂_det).unit
  let γ₂_mat : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(3 + 9 * Complex.I) / 10, (-1 - 3 * Complex.I) / 10;
      (1 + 3 * Complex.I) / 10, (3 + 9 * Complex.I) / 10]
  have hγ₂_det : IsUnit γ₂_mat.det := by
    rw [Matrix.det_fin_two]
    refine Ne.isUnit fun h0 ↦ ?_
    have hval : ((3 + 9 * Complex.I) / 10) * ((3 + 9 * Complex.I) / 10) -
        ((-1 - 3 * Complex.I) / 10) * ((1 + 3 * Complex.I) / 10) =
        (-4 + 3 * Complex.I) / 5 := by
      ring_nf
      simp [Complex.I_sq]
      ring
    have hsimp : γ₂_mat 0 0 * γ₂_mat 1 1 - γ₂_mat 0 1 * γ₂_mat 1 0 =
        (-4 + 3 * Complex.I) / 5 := by
      simpa [γ₂_mat] using hval
    rw [hsimp] at h0
    have him := congrArg Complex.im h0
    simp at him
  let γ₂_gl : GL (Fin 2) ℂ := ((Matrix.isUnit_iff_isUnit_det γ₂_mat).mpr hγ₂_det).unit
  have hγ₂_mem : γ₂_gl ∈ quasiSplitUnitaryGroup Complex.conjAe.toRingHom 2 := by
    rw [mem_quasiSplitUnitaryGroup_iff]
    ext i j
    change ((γ₂_mat.map (starRingEnd ℂ))ᵀ * pinnedAntidiagMatrix ℂ 2 * γ₂_mat) i j =
      pinnedAntidiagMatrix ℂ 2 i j
    fin_cases i <;> fin_cases j <;>
      simp [γ₂_mat, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
      ring_nf
    all_goals
      rw [Complex.I_sq]
      norm_num
  let γ₂ : quasiSplitUnitaryGroup Complex.conjAe.toRingHom 2 := ⟨γ₂_gl, hγ₂_mem⟩
  have hnorm₂ : pinnedTwistedNorm Complex.conjAe.toRingHom 2 δ₂ = (γ₂ : GL (Fin 2) ℂ) := by
    rw [pinnedTwistedNorm_eq_iff]
    apply Units.ext
    ext i j
    change (δ₂_mat * pinnedAntidiagMatrix ℂ 2) i j =
      (γ₂_mat * pinnedAntidiagMatrix ℂ 2 * (δ₂_mat.map (starRingEnd ℂ))ᵀ) i j
    fin_cases i <;> fin_cases j <;>
    · simp [δ₂_mat, γ₂_mat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        map_ofNat]
      ring_nf
      simp only [Complex.I_sq]
      ring
  have hγ₂_char : ((γ₂ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
      (X - C Complex.I) * (X - C ((3 + 4 * Complex.I) / 5)) := by
    rw [Matrix.charpoly_fin_two]
    have htr : γ₂_mat.trace = (3 + 9 * Complex.I) / 5 := by
      simp [Matrix.trace, Fin.sum_univ_two, γ₂_mat]
      ring
    have hdt : γ₂_mat.det = (-4 + 3 * Complex.I) / 5 := by
      rw [Matrix.det_fin_two]
      simp only [γ₂_mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring_nf
      simp [Complex.I_sq]
      ring
    change X ^ 2 - C γ₂_mat.trace * X + C γ₂_mat.det = _
    rw [htr, hdt]
    have hs1 : (3 + 9 * Complex.I) / 5 = Complex.I + (3 + 4 * Complex.I) / 5 := by ring
    have hs2 : (-4 + 3 * Complex.I) / 5 = Complex.I * ((3 + 4 * Complex.I) / 5) := by
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [hs1, hs2, map_add, map_mul]
    ring
  have heig_ne : Complex.I ≠ (3 + 4 * Complex.I) / 5 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hγ₂_srs : IsRegularSemisimpleUnitary γ₂ := by
    rw [isRegularSemisimpleUnitary_iff, isStronglyRegularSemisimple_iff, hγ₂_char]
    exact separable_mul_linear_of_ne heig_ne
  have hδ₂_srs : IsRegularSemisimpleDelta Complex.conjAe.toRingHom 2 δ₂ := by
    rw [isRegularSemisimpleDelta_iff, hnorm₂]
    exact hγ₂_srs
  have hbij₂ :
      stableThetaNormEquivStableUnitary ℝ ℂ hσ 2
          (Quotient.mk (stableThetaConjSetoid ℝ ℂ Complex.conjAe 2) ⟨δ₂, hδ₂_srs⟩) =
        Quotient.mk (stableUnitaryConjSetoid Complex.conjAe.toRingHom 2) ⟨γ₂, hγ₂_srs⟩ := by
    refine (charpoly_stableThetaNormEquivStableUnitary ℝ ℂ hσ ⟨δ₂, hδ₂_srs⟩ ⟨γ₂, hγ₂_srs⟩).mpr ?_
    rw [hnorm₂]
  have hnorm_e1 : star Complex.I * Complex.I = 1 := by
    rw [Complex.star_def, Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
  have hnorm_e2 : star ((3 + 4 * Complex.I) / 5) * ((3 + 4 * Complex.I) / 5) = 1 := by
    rw [Complex.star_def]
    simp only [map_div₀, map_add, map_mul, map_ofNat, Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
    norm_num
  let δ₂'_mat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; -1, 1]
  have hδ₂'_det : IsUnit δ₂'_mat.det := by
    rw [Matrix.det_fin_two]
    simp [δ₂'_mat]
  let δ₂' : GL (Fin 2) ℂ := ((Matrix.isUnit_iff_isUnit_det δ₂'_mat).mpr hδ₂'_det).unit
  let γ₂'_mat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  have hγ₂'_det : IsUnit γ₂'_mat.det := by
    rw [Matrix.det_fin_two]
    simp [γ₂'_mat]
  let γ₂'_gl : GL (Fin 2) ℂ := ((Matrix.isUnit_iff_isUnit_det γ₂'_mat).mpr hγ₂'_det).unit
  have hγ₂'_mem : γ₂'_gl ∈ quasiSplitUnitaryGroup Complex.conjAe.toRingHom 2 := by
    rw [mem_quasiSplitUnitaryGroup_iff]
    ext i j
    change ((γ₂'_mat.map (starRingEnd ℂ))ᵀ * pinnedAntidiagMatrix ℂ 2 * γ₂'_mat) i j =
      pinnedAntidiagMatrix ℂ 2 i j
    fin_cases i <;> fin_cases j <;>
    · simp [γ₂'_mat, Matrix.mul_apply, Fin.sum_univ_two]
  let γ₂' : quasiSplitUnitaryGroup Complex.conjAe.toRingHom 2 := ⟨γ₂'_gl, hγ₂'_mem⟩
  have hnorm₂' : pinnedTwistedNorm Complex.conjAe.toRingHom 2 δ₂' = (γ₂' : GL (Fin 2) ℂ) := by
    rw [pinnedTwistedNorm_eq_iff]
    apply Units.ext
    ext i j
    change (δ₂'_mat * pinnedAntidiagMatrix ℂ 2) i j =
      (γ₂'_mat * pinnedAntidiagMatrix ℂ 2 * (δ₂'_mat.map (starRingEnd ℂ))ᵀ) i j
    fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.map_apply,
        pinnedAntidiagMatrix_apply, δ₂'_mat, γ₂'_mat, Fin.val_zero, Fin.val_one]
      norm_num
  have hγ₂'_char :
      ((γ₂' : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
        (X - C Complex.I) * (X - C (-Complex.I)) := by
    rw [Matrix.charpoly_fin_two]
    have htr : γ₂'_mat.trace = 0 := by
      simp [Matrix.trace, Fin.sum_univ_two, γ₂'_mat]
    have hdt : γ₂'_mat.det = 1 := by
      rw [Matrix.det_fin_two]
      simp [γ₂'_mat]
    change X ^ 2 - C γ₂'_mat.trace * X + C γ₂'_mat.det = _
    rw [htr, hdt, map_zero, zero_mul, sub_zero, map_one]
    have hfac : (X - C Complex.I) * (X - C (-Complex.I)) = X ^ 2 - C (Complex.I ^ 2) := by
      rw [map_neg, map_pow]
      ring
    rw [hfac, Complex.I_sq, map_neg, map_one, sub_neg_eq_add]
  have heig'_ne : Complex.I ≠ -Complex.I := fun h ↦ by
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hγ₂'_srs : IsRegularSemisimpleUnitary γ₂' := by
    rw [isRegularSemisimpleUnitary_iff, isStronglyRegularSemisimple_iff, hγ₂'_char]
    exact separable_mul_linear_of_ne heig'_ne
  have hδ₂'_srs : IsRegularSemisimpleDelta Complex.conjAe.toRingHom 2 δ₂' := by
    rw [isRegularSemisimpleDelta_iff, hnorm₂']
    exact hγ₂'_srs
  have hch_ne :
      ((γ₂ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly ≠
        ((γ₂' : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly := by
    intro heq
    have hev := congrArg (Polynomial.eval (-Complex.I)) heq
    rw [hγ₂_char, hγ₂'_char] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, mul_zero] at hev
    rcases mul_eq_zero.mp hev with h1 | h2
    · have him := congrArg Complex.im h1
      simp at him
      linarith
    · have hre := congrArg Complex.re h2
      simp at hre
  have hne_γ₂ :
      Quotient.mk (stableUnitaryConjSetoid Complex.conjAe.toRingHom 2) ⟨γ₂, hγ₂_srs⟩ ≠
        Quotient.mk (stableUnitaryConjSetoid Complex.conjAe.toRingHom 2) ⟨γ₂', hγ₂'_srs⟩ := by
    intro hqeq
    have hst := (stableUnitaryConjSetoid_iff Complex.conjAe.toRingHom 2 _ _).mp
      (Quotient.exact hqeq)
    exact hch_ne ((isStablyConjugateUnitary_iff_charpoly_eq hγ₂_srs).mp hst)
  have hne_δ₂ :
      Quotient.mk (stableThetaConjSetoid ℝ ℂ Complex.conjAe 2) ⟨δ₂, hδ₂_srs⟩ ≠
        Quotient.mk (stableThetaConjSetoid ℝ ℂ Complex.conjAe 2) ⟨δ₂', hδ₂'_srs⟩ := by
    intro hqeq
    have hst := (stableThetaConjSetoid_iff ℝ ℂ Complex.conjAe 2 _ _).mp (Quotient.exact hqeq)
    have hch := (isStablyThetaConjugate_iff_charpoly_twistedNorm_eq ℝ ℂ hσ hδ₂_srs).mp hst
    rw [hnorm₂, hnorm₂'] at hch
    exact hch_ne hch
  exact ⟨hq, hσ, δ₁, γ₁, hδ₁_srs, hγ₁_srs, δ₂, δ₂', γ₂, γ₂', hδ₂_srs, hγ₂_srs, hδ₂'_srs, hγ₂'_srs,
    rfl, rfl, hnorm₁, hbij₁, hne₁, rfl, rfl, hnorm₂, hγ₂_char, hnorm_e1, hnorm_e2, hbij₂, rfl, rfl,
    hnorm₂', hne_δ₂, hne_γ₂⟩

end StableBijection

end UnitaryEndoscopy

