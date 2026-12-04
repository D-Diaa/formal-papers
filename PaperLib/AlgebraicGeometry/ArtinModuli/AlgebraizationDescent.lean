module

public import PaperLib.AlgebraicGeometry.ArtinModuli.ArtinApproximation
public import PaperLib.AlgebraicGeometry.ArtinModuli.LimitPreserving
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg

/-!
# Descent, Étale Neighbourhood Quotients, and Artinian Thickening Helpers

This module provides the auxiliary descent and infinitesimal-quotient infrastructure used in
`PaperLib.AlgebraicGeometry.ArtinModuli.AlgebraizationProof` to prove Artin's Algebraization
Theorem:

1. Infinitesimal quotient bijectivity for étale neighbourhoods
   (`neighbourhood_quotient_pow_bijective`, `polyQuotientPowEquiv`) and lifting finite polynomial
   systems from `polyHensel k r` to a single étale neighbourhood (`exists_stage_family_eq_zero`).
2. Packaging finite-dimensional quotients `A ⧸ (ker πA)^(n+1)` as objects and surjective
   transitions in `ArtinLocalAlg.{u, u} k k` (`augQuotientArtin`, `augQuotientTransition`), and
   nilpotent-Nakayama surjectivity modulo the square of the maximal ideal
   (`surjective_of_surjective_mod_sq`).
3. Filtered colimit descent of a section `ξ ∈ F(R)` along a Cohen presentation `k⟦X⟧ → R` to a
   finitely generated subalgebra quotient `psSubalg S₁ ⧸ psSubalgIdeal f`
   (`exists_subalgebra_stage_descent`).

## Main declarations

- `TauCeti.Deformation.neighbourhood_quotient_pow_bijective`: every étale neighbourhood `E` of
  `(R₀, I₀)` induces a bijection `R₀ ⧸ I₀^n ≃ E ⧸ I₀^n E` for all `n`.
- `TauCeti.Deformation.polyQuotientPowEquiv`: canonical `k`-algebra isomorphism
  `k[X₀, …, X_{r-1}] ⧸ (X)^n ≃ₐ[k] k⟦X₀, …, X_{r-1}⟧ ⧸ 𝔪^n`.
- `TauCeti.Deformation.exists_stage_family_eq_zero`: lifts a solution in `polyHensel k r` of
  finitely many polynomial equations to a single étale neighbourhood.
- `TauCeti.Deformation.isLocalRing_augQuotient`, `TauCeti.Deformation.augQuotient_surjective`,
  `TauCeti.Deformation.augQuotientArtin`, `TauCeti.Deformation.augQuotientTransition`:
  Artinian local thickenings `A ⧸ (ker πA)^(n+1)` and surjective transition maps in
  `ArtinLocalAlg.{u, u} k k`.
- `TauCeti.Deformation.surjective_of_surjective_mod_sq`: nilpotent Nakayama surjectivity modulo
  the square of the augmentation ideal.
- `TauCeti.Deformation.psSubalg`, `TauCeti.Deformation.psSubalgIdeal`,
  `TauCeti.Deformation.psSubalgProj`, `TauCeti.Deformation.exists_subalgebra_stage_descent`:
  filtered colimit descent along `k⟦X⟧ ↠ R` to a finitely generated subalgebra quotient.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace TauCeti.Deformation

/-! ### 1. Étale Neighbourhood Infinitesimal Quotients and Relation Lifting -/

section NeighbourhoodHelpers

/-- Every étale neighbourhood `E` of `(R₀, I₀)` induces a bijection on quotients modulo every
power `I₀ ^ n`. -/
theorem neighbourhood_quotient_pow_bijective {R₀ : Type u} [CommRing R₀] (I₀ : Ideal R₀)
    (E : TauCeti.Henselization.Neighbourhood.{u, u} I₀) (n : ℕ) :
    Function.Bijective (TauCeti.Henselization.reducedMap (I₀ ^ n) E.obj) := by
  let st : E.obj →ₐ[R₀] TauCeti.Henselization.algebra I₀ := TauCeti.Henselization.stage I₀ E
  have hker : (I₀ ^ n).map (algebraMap R₀ E.obj) ≤
      RingHom.ker (((Ideal.Quotient.mkₐ R₀ (TauCeti.Henselization.extended I₀ ^ n)).comp
        st).toRingHom) := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.comp_apply, st.commutes, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hr
  let g : E.obj ⧸ (I₀ ^ n).map (algebraMap R₀ E.obj) →ₐ[R₀] R₀ ⧸ I₀ ^ n :=
    Ideal.Quotient.liftₐ ((I₀ ^ n).map (algebraMap R₀ E.obj))
      ((TauCeti.Henselization.quotientPowEquiv I₀ n).symm.toAlgHom.comp
        ((Ideal.Quotient.mkₐ R₀ (TauCeti.Henselization.extended I₀ ^ n)).comp st))
      (fun a ha ↦ by
        have h0 : Ideal.Quotient.mk (TauCeti.Henselization.extended I₀ ^ n) (st a) = 0 :=
          hker ha
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, h0, map_zero])
  have hleft : ∀ x : R₀ ⧸ I₀ ^ n, g (TauCeti.Henselization.reducedMap (I₀ ^ n) E.obj x) = x := by
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [TauCeti.Henselization.reducedMap_mk]
    change (TauCeti.Henselization.quotientPowEquiv I₀ n).symm
      (Ideal.Quotient.mk (TauCeti.Henselization.extended I₀ ^ n) (st (algebraMap R₀ E.obj r))) = _
    rw [st.commutes, ← TauCeti.Henselization.quotientPowEquiv_mk]
    exact (TauCeti.Henselization.quotientPowEquiv I₀ n).symm_apply_apply _
  let redAlg : R₀ ⧸ I₀ ^ n →ₐ[R₀] E.obj ⧸ (I₀ ^ n).map (algebraMap R₀ E.obj) :=
    { toRingHom := TauCeti.Henselization.reducedMap (I₀ ^ n) E.obj
      commutes' := fun r ↦ TauCeti.Henselization.reducedMap_mk (I₀ ^ n) E.obj r }
  have hjac : I₀.map (algebraMap R₀ (E.obj ⧸ (I₀ ^ n).map (algebraMap R₀ E.obj))) ≤
      Ideal.jacobson ⊥ := by
    let Q := E.obj ⧸ (I₀ ^ n).map (algebraMap R₀ E.obj)
    let K : Ideal Q := I₀.map (algebraMap R₀ Q)
    have hKn : K ^ n = ⊥ := by
      rw [← Ideal.map_pow, IsScalarTower.algebraMap_eq R₀ E.obj Q, ← Ideal.map_map,
        Ideal.Quotient.algebraMap_eq, Ideal.map_quotient_self]
    intro x hx
    rw [Ideal.jacobson_bot, Ring.mem_jacobson_iff]
    intro y
    have hnil : IsNilpotent (-(x * y)) := by
      refine ⟨n, ?_⟩
      have hxyn : (-(x * y)) ^ n ∈ K ^ n :=
        Ideal.pow_mem_pow (Submodule.neg_mem _ (Ideal.mul_mem_right y K hx)) n
      rw [hKn] at hxyn
      exact hxyn
    have hu : IsUnit (1 - (-(x * y))) := hnil.isUnit_one_sub
    simpa [sub_neg_eq_add, add_comm] using hu
  have hcomp_eq : (redAlg.comp g).comp (Ideal.Quotient.mkₐ R₀ _) =
      Ideal.Quotient.mkₐ R₀ ((I₀ ^ n).map (algebraMap R₀ E.obj)) :=
    E.property.algHom_ext hjac
  have hright : ∀ y : E.obj ⧸ (I₀ ^ n).map (algebraMap R₀ E.obj),
      TauCeti.Henselization.reducedMap (I₀ ^ n) E.obj (g y) = y := by
    intro y
    obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact DFunLike.congr_fun hcomp_eq e
  exact ⟨Function.LeftInverse.injective hleft, fun y ↦ ⟨g y, hright y⟩⟩

/-- Canonical `k`-algebra isomorphism `k[X₀, …, X_{r-1}] ⧸ (X)^n ≃ₐ[k] k⟦X₀, …, X_{r-1}⟧ ⧸ 𝔪^n`. -/
noncomputable def polyQuotientPowEquiv {k : Type u} [Field k] (r n : ℕ) :
    (MvPolynomial (Fin r) k ⧸ MvPolynomial.idealOfVars (Fin r) k ^ n) ≃ₐ[k]
      (MvPowerSeries (Fin r) k ⧸ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ n) :=
  let R₀ := MvPolynomial (Fin r) k
  let I₀ := MvPolynomial.idealOfVars (Fin r) k
  let P := MvPowerSeries (Fin r) k
  let 𝔪 := IsLocalRing.maximalIdeal P
  let coeAlg : R₀ →ₐ[k] P :=
    { toRingHom := MvPolynomial.coeToMvPowerSeries.ringHom
      commutes' := fun c ↦ by
        ext d
        change MvPowerSeries.coeff d ((MvPolynomial.C c : R₀) : P) =
          MvPowerSeries.coeff d (MvPowerSeries.C c)
        rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_C, MvPowerSeries.coeff_C]
        by_cases h : d = 0 <;> simp [h, eq_comm] }
  have hmap : I₀ ^ n ≤ RingHom.ker (((Ideal.Quotient.mkₐ k (𝔪 ^ n)).comp coeAlg).toRingHom) := by
    intro p hp
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      mem_pow_maximalIdeal_mvPowerSeries_iff]
    intro d hd
    have hcoeff : p.coeff d = 0 := (MvPolynomial.mem_pow_idealOfVars_iff' n p).mp hp d hd
    change MvPowerSeries.coeff d (MvPolynomial.coeToMvPowerSeries.ringHom p) = 0
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe]
    exact hcoeff
  let f : R₀ ⧸ I₀ ^ n →ₐ[k] P ⧸ 𝔪 ^ n :=
    Ideal.Quotient.liftₐ (I₀ ^ n) ((Ideal.Quotient.mkₐ k (𝔪 ^ n)).comp coeAlg) hmap
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_pow_idealOfVars_iff']
    have hq' : Ideal.Quotient.mk (𝔪 ^ n) (p : P) = 0 := hq
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_pow_maximalIdeal_mvPowerSeries_iff] at hq'
    intro d hd
    simpa [MvPolynomial.coeff_coe] using hq' d hd
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨Ideal.Quotient.mk (I₀ ^ n) (MvPowerSeries.truncTotal n g), ?_⟩
    change Ideal.Quotient.mk (𝔪 ^ n) (coeAlg (MvPowerSeries.truncTotal n g)) =
      Ideal.Quotient.mk (𝔪 ^ n) g
    rw [Ideal.Quotient.eq, mem_pow_maximalIdeal_mvPowerSeries_iff]
    intro d hd
    rw [map_sub]
    change MvPowerSeries.coeff d ((MvPowerSeries.truncTotal n g : R₀) : P) -
      MvPowerSeries.coeff d g = 0
    rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hd, sub_self]
  AlgEquiv.ofBijective f ⟨hinj, hsurj⟩

/-- Evaluating `polyQuotientPowEquiv r n` on the coset of a polynomial `p` modulo `(X)^n` yields
the coset of its power-series coercion modulo `𝔪^n`. -/
@[simp, grind =]
theorem polyQuotientPowEquiv_mk {k : Type u} [Field k] (r n : ℕ)
    (p : MvPolynomial (Fin r) k) :
    polyQuotientPowEquiv r n (Ideal.Quotient.mk (MvPolynomial.idealOfVars (Fin r) k ^ n) p) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ n)
        (p : MvPowerSeries (Fin r) k) := rfl

/-- If an element of an étale neighbourhood vanishes in the henselization, it already vanishes in
some further étale neighbourhood. -/
private theorem exists_neighbourhood_hom_map_eq_zero {R₀ : Type u} [CommRing R₀] (I₀ : Ideal R₀)
    (E : TauCeti.Henselization.Neighbourhood.{u, u} I₀) (x : E.obj)
    (hx : TauCeti.Henselization.stage I₀ E x = 0) :
    ∃ (E' : TauCeti.Henselization.Neighbourhood.{u, u} I₀) (u : E ⟶ E'), u.hom.hom x = 0 := by
  let e := equivSmallModel.{u} (TauCeti.Henselization.Neighbourhood.{u, u} I₀)
  have : IsFiltered (SmallModel.{u} (TauCeti.Henselization.Neighbourhood.{u, u} I₀)) :=
    IsFiltered.of_equivalence e
  let j := e.functor.obj E
  let u₀ : E ⟶ e.inverse.obj j := e.unitIso.hom.app E
  let x' : (TauCeti.Henselization.diagram I₀).obj j := u₀.hom.hom x
  have hcol : colimit.ι (TauCeti.Henselization.diagram I₀) j x' =
      colimit.ι (TauCeti.Henselization.diagram I₀) j 0 := by
    have hinv_inj : Function.Injective
        (TauCeti.Henselization.algebraIsoColimitDiagram I₀).inv.hom := by
      have hsec : Function.LeftInverse
          (TauCeti.Henselization.algebraIsoColimitDiagram I₀).hom.hom
          (TauCeti.Henselization.algebraIsoColimitDiagram I₀).inv.hom := fun a ↦ by
        have h := congrArg (fun m ↦ m.hom a)
          (TauCeti.Henselization.algebraIsoColimitDiagram I₀).inv_hom_id
        simp only [CommAlgCat.hom_comp, CommAlgCat.hom_id, AlgHom.comp_apply, AlgHom.id_apply] at h
        exact h
      exact hsec.injective
    apply hinv_inj
    have h1 := DFunLike.congr_fun
      (TauCeti.Henselization.algebraIsoColimitDiagram_inv_comp_ι I₀ j) x'
    have h2 := DFunLike.congr_fun
      (TauCeti.Henselization.algebraIsoColimitDiagram_inv_comp_ι I₀ j) 0
    simp only [AlgHom.comp_apply] at h1 h2
    rw [h1, h2, map_zero]
    change TauCeti.Henselization.stage I₀ (e.inverse.obj j) (u₀.hom.hom x) = 0
    rw [TauCeti.Henselization.stage_hom_apply, hx]
  obtain ⟨k', f, g, hfg⟩ := Concrete.colimit_exists_of_rep_eq
    (TauCeti.Henselization.diagram I₀) x' 0 hcol
  refine ⟨e.inverse.obj k', u₀ ≫ e.inverse.map f, ?_⟩
  have hzero : ((TauCeti.Henselization.diagram I₀).map g).hom 0 = 0 := map_zero _
  change ((TauCeti.Henselization.diagram I₀).map f).hom x' = 0
  rw [hfg, hzero]

/-- Given a family of solutions `y' : Fin M → polyHensel k r` to finitely many polynomial equations
`Q ℓ = 0`, lift both `y'` and the vanishing of every `Q ℓ` to a single étale neighbourhood `E`. -/
theorem exists_stage_family_eq_zero {k : Type u} [Field k] {r M K : ℕ}
    (Q : Fin K → MvPolynomial (Fin r ⊕ Fin M) k)
    (y' : Fin M → polyHensel k r)
    (hQ : ∀ ℓ, evalPolyHensel y' (Q ℓ) = 0) :
    ∃ (E : TauCeti.Henselization.Neighbourhood.{u, u} (MvPolynomial.idealOfVars (Fin r) k))
      (b : Fin M → E.obj),
      (∀ j, TauCeti.Henselization.stage (MvPolynomial.idealOfVars (Fin r) k) E (b j) = y' j) ∧
      (∀ ℓ, MvPolynomial.eval₂Hom
        ((algebraMap (MvPolynomial (Fin r) k) E.obj).comp MvPolynomial.C)
        (Sum.elim (fun i ↦ algebraMap (MvPolynomial (Fin r) k) E.obj (MvPolynomial.X i)) b)
        (Q ℓ) = 0) := by
  let R₀ := MvPolynomial (Fin r) k
  let I₀ := MvPolynomial.idealOfVars (Fin r) k
  obtain ⟨E₀, b₀, hb₀⟩ := TauCeti.Henselization.exists_stage_family I₀ y'
  let ev (E : TauCeti.Henselization.Neighbourhood.{u, u} I₀) (b : Fin M → E.obj) :
      MvPolynomial (Fin r ⊕ Fin M) k →+* E.obj :=
    MvPolynomial.eval₂Hom ((algebraMap R₀ E.obj).comp MvPolynomial.C)
      (Sum.elim (fun i ↦ algebraMap R₀ E.obj (MvPolynomial.X i)) b)
  have hev_stage : ∀ (E : TauCeti.Henselization.Neighbourhood.{u, u} I₀) (b : Fin M → E.obj),
      (∀ j, TauCeti.Henselization.stage I₀ E (b j) = y' j) →
      ∀ P, TauCeti.Henselization.stage I₀ E (ev E b P) = evalPolyHensel y' P := by
    intro E b hb P
    change ((TauCeti.Henselization.stage I₀ E).toRingHom.comp (ev E b)) P = evalPolyHensel y' P
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev,
        MvPolynomial.eval₂Hom_C]
      rw [(TauCeti.Henselization.stage I₀ E).commutes, evalPolyHensel_C]
    · intro t
      cases t with
      | inl i =>
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev,
          MvPolynomial.eval₂Hom_X', Sum.elim_inl]
        rw [(TauCeti.Henselization.stage I₀ E).commutes, evalPolyHensel_X_inl]
      | inr j =>
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev,
          MvPolynomial.eval₂Hom_X', Sum.elim_inr]
        rw [hb j, evalPolyHensel_X_inr]
  have hev_map : ∀ {E₁ E₂ : TauCeti.Henselization.Neighbourhood.{u, u} I₀} (u : E₁ ⟶ E₂)
      (b : Fin M → E₁.obj) (P : MvPolynomial (Fin r ⊕ Fin M) k),
      u.hom.hom (ev E₁ b P) = ev E₂ (fun j ↦ u.hom.hom (b j)) P := by
    intro E₁ E₂ u b P
    change (u.hom.hom.toRingHom.comp (ev E₁ b)) P = ev E₂ (fun j ↦ u.hom.hom (b j)) P
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev,
        MvPolynomial.eval₂Hom_C]
      exact u.hom.hom.commutes (MvPolynomial.C c)
    · intro t
      cases t with
      | inl i =>
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev,
          MvPolynomial.eval₂Hom_X', Sum.elim_inl]
        exact u.hom.hom.commutes (MvPolynomial.X i)
      | inr j =>
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev,
          MvPolynomial.eval₂Hom_X', Sum.elim_inr]
  have hkill : ∀ m : ℕ, ∃ (E : TauCeti.Henselization.Neighbourhood.{u, u} I₀) (u : E₀ ⟶ E),
      ∀ ℓ : Fin K, ℓ.val < m → u.hom.hom (ev E₀ b₀ (Q ℓ)) = 0 := by
    intro m
    induction m with
    | zero =>
      exact ⟨E₀, 𝟙 E₀, fun ℓ hlt ↦ absurd hlt (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨E, u, hu⟩ := ih
      by_cases hm : m < K
      · let ℓ₀ : Fin K := ⟨m, hm⟩
        have hst0 : TauCeti.Henselization.stage I₀ E (u.hom.hom (ev E₀ b₀ (Q ℓ₀))) = 0 := by
          rw [TauCeti.Henselization.stage_hom_apply, hev_stage E₀ b₀ hb₀, hQ ℓ₀]
        obtain ⟨E', v, hv⟩ := exists_neighbourhood_hom_map_eq_zero I₀ E _ hst0
        refine ⟨E', u ≫ v, fun ℓ hlt ↦ ?_⟩
        change v.hom.hom (u.hom.hom (ev E₀ b₀ (Q ℓ))) = 0
        by_cases heq : ℓ.val = m
        · have hℓ : ℓ = ℓ₀ := Fin.ext heq
          rw [hℓ]
          exact hv
        · rw [hu ℓ (by omega), map_zero]
      · exact ⟨E, u, fun ℓ _ ↦ hu ℓ (by omega)⟩
  obtain ⟨E, u, hu⟩ := hkill K
  refine ⟨E, fun j ↦ u.hom.hom (b₀ j), fun j ↦ ?_, fun ℓ ↦ ?_⟩
  · rw [TauCeti.Henselization.stage_hom_apply, hb₀ j]
  · rw [← hev_map u b₀ (Q ℓ)]
    exact hu ℓ ℓ.isLt

end NeighbourhoodHelpers

/-! ### 2. Artinian Local Quotients and Nilpotent Nakayama Surjectivity -/

section ArtinQuotients

/-- The quotient `A ⧸ (ker πA)^(n+1)` of an augmented `k`-algebra is a local ring. -/
theorem isLocalRing_augQuotient {k : Type u} [Field k] {A : Type u} [CommRing A]
    [Algebra k A] (πA : A →ₐ[k] k) (n : ℕ) :
    IsLocalRing (A ⧸ RingHom.ker πA.toRingHom ^ (n + 1)) := by
  let J := RingHom.ker πA.toRingHom
  let Q := A ⧸ J ^ (n + 1)
  let πQ : Q →ₐ[k] k :=
    Ideal.Quotient.liftₐ (J ^ (n + 1)) πA (fun a ha ↦ Ideal.pow_le_self (Nat.succ_ne_zero n) ha)
  have : Nontrivial Q := by
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    have h := congrArg πQ h01
    simp only [map_zero, map_one, zero_ne_one] at h
  have hnil : ∀ q : Q, πQ q = 0 → IsNilpotent q := by
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨n + 1, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hq (n + 1)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun q ↦ ?_
  by_cases hq : πQ q = 0
  · exact Or.inr (hnil q hq).isUnit_one_sub
  · left
    let z : Q := 1 - algebraMap k Q (πQ q)⁻¹ * q
    have hz : πQ z = 0 := by
      simp only [z, map_sub, map_one, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, inv_mul_cancel₀ hq, sub_self]
    have hu : IsUnit (algebraMap k Q (πQ q)⁻¹ * q) := by
      simpa [z] using (hnil z hz).isUnit_one_sub
    exact isUnit_of_mul_isUnit_right hu

/-- Surjectivity of the augmentation map on `A ⧸ (ker πA)^(n+1)`. -/
theorem augQuotient_surjective {k : Type u} [Field k] {A : Type u} [CommRing A]
    [Algebra k A] (πA : A →ₐ[k] k) (n : ℕ) :
    Function.Surjective (Ideal.Quotient.liftₐ (RingHom.ker πA.toRingHom ^ (n + 1)) πA
      (fun _ ha ↦ RingHom.mem_ker.mp (Ideal.pow_le_self (Nat.succ_ne_zero n) ha))) :=
  fun c ↦ ⟨Ideal.Quotient.mk _ (algebraMap k A c), by
    change πA (algebraMap k A c) = c
    exact πA.commutes c⟩

/-- Package `A ⧸ (ker πA)^(n+1)` as an object of `ArtinLocalAlg.{u, u} k k` when it is
finite-dimensional over `k`. -/
noncomputable abbrev augQuotientArtin {k : Type u} [Field k] (A : Type u) [CommRing A]
    [Algebra k A] (πA : A →ₐ[k] k) (n : ℕ)
    (hfin : Module.Finite k (A ⧸ RingHom.ker πA.toRingHom ^ (n + 1))) :
    ArtinLocalAlg.{u, u} k k :=
  let _ : Module.Finite k (A ⧸ RingHom.ker πA.toRingHom ^ (n + 1)) := hfin
  let _ : IsArtinianRing (A ⧸ RingHom.ker πA.toRingHom ^ (n + 1)) :=
    isArtinian_of_tower k (inferInstance : IsArtinian k _)
  let _ : IsLocalRing (A ⧸ RingHom.ker πA.toRingHom ^ (n + 1)) :=
    isLocalRing_augQuotient πA n
  ArtinLocalAlg.mk' (A ⧸ RingHom.ker πA.toRingHom ^ (n + 1))
    (Ideal.Quotient.liftₐ (RingHom.ker πA.toRingHom ^ (n + 1)) πA
      (fun _ ha ↦ RingHom.mem_ker.mp (Ideal.pow_le_self (Nat.succ_ne_zero n) ha)))
    (augQuotient_surjective πA n)

/-- Evaluating the augmentation of `augQuotientArtin A πA n hfin` on the coset of `a : A`
recovers `πA a`. -/
theorem augQuotientArtin_augmentation_mk {k : Type u} [Field k] (A : Type u) [CommRing A]
    [Algebra k A] (πA : A →ₐ[k] k) (n : ℕ)
    (hfin : Module.Finite k (A ⧸ RingHom.ker πA.toRingHom ^ (n + 1))) (a : A) :
    (augQuotientArtin A πA n hfin).augmentation
      (Ideal.Quotient.mk (RingHom.ker πA.toRingHom ^ (n + 1)) a) = πA a := by
  let _ : Module.Finite k (A ⧸ RingHom.ker πA.toRingHom ^ (n + 1)) := hfin
  let _ : IsArtinianRing (A ⧸ RingHom.ker πA.toRingHom ^ (n + 1)) :=
    isArtinian_of_tower k (inferInstance : IsArtinian k _)
  let _ : IsLocalRing (A ⧸ RingHom.ker πA.toRingHom ^ (n + 1)) :=
    isLocalRing_augQuotient πA n
  exact DFunLike.congr_fun
    (ArtinLocalAlg.augmentation_mk' (Λ := k) (k := k)
      (A ⧸ RingHom.ker πA.toRingHom ^ (n + 1))
      (Ideal.Quotient.liftₐ (RingHom.ker πA.toRingHom ^ (n + 1)) πA
        (fun _ ha ↦ RingHom.mem_ker.mp (Ideal.pow_le_self (Nat.succ_ne_zero n) ha)))
      (augQuotient_surjective πA n))
    (Ideal.Quotient.mk (RingHom.ker πA.toRingHom ^ (n + 1)) a)

/-- The underlying `k`-algebra homomorphism of `(augQuotientArtin A πA n hfin).obj.hom` coincides
with `(augQuotientArtin A πA n hfin).augmentation`. -/
theorem augQuotientArtin_obj_hom_hom {k : Type u} [Field k] (A : Type u) [CommRing A]
    [Algebra k A] (πA : A →ₐ[k] k) (n : ℕ)
    (hfin : Module.Finite k (A ⧸ RingHom.ker πA.toRingHom ^ (n + 1))) :
    (augQuotientArtin A πA n hfin).obj.hom.hom = (augQuotientArtin A πA n hfin).augmentation := by
  apply AlgHom.ext
  intro q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [augQuotientArtin_augmentation_mk]
  rfl

/-- Surjective transition morphism `augQuotientArtin A πA (n + 1) ⟶ augQuotientArtin A πA n`. -/
noncomputable def augQuotientTransition {k : Type u} [Field k] (A : Type u) [CommRing A]
    [Algebra k A] (πA : A →ₐ[k] k) (n : ℕ)
    (hfin₁ : Module.Finite k (A ⧸ RingHom.ker πA.toRingHom ^ (n + 2)))
    (hfin₀ : Module.Finite k (A ⧸ RingHom.ker πA.toRingHom ^ (n + 1))) :
    augQuotientArtin A πA (n + 1) hfin₁ ⟶ augQuotientArtin A πA n hfin₀ :=
  ArtinLocalAlg.homMk'
    (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))))
    (by
      apply AlgHom.ext
      intro q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      change (augQuotientArtin A πA n hfin₀).augmentation
        (Ideal.Quotient.mk (RingHom.ker πA.toRingHom ^ (n + 1)) a) =
        (augQuotientArtin A πA (n + 1) hfin₁).augmentation
          (Ideal.Quotient.mk (RingHom.ker πA.toRingHom ^ (n + 2)) a)
      rw [augQuotientArtin_augmentation_mk, augQuotientArtin_augmentation_mk])

/-- The underlying `k`-algebra homomorphism of `augQuotientTransition A πA n hfin₁ hfin₀` is the
canonical quotient factor map from modulo `(ker πA)^(n+2)` to modulo `(ker πA)^(n+1)`. -/
@[simp, grind =]
theorem augQuotientTransition_hom_left_hom {k : Type u} [Field k] (A : Type u) [CommRing A]
    [Algebra k A] (πA : A →ₐ[k] k) (n : ℕ)
    (hfin₁ : Module.Finite k (A ⧸ RingHom.ker πA.toRingHom ^ (n + 2)))
    (hfin₀ : Module.Finite k (A ⧸ RingHom.ker πA.toRingHom ^ (n + 1))) :
    (augQuotientTransition A πA n hfin₁ hfin₀).hom.left.hom =
      Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))) :=
  ArtinLocalAlg.homMk'_hom_left_hom _ _

/-- The underlying `k`-algebra homomorphism of `augQuotientTransition A πA n hfin₁ hfin₀` is
surjective. -/
theorem augQuotientTransition_surjective {k : Type u} [Field k] (A : Type u) [CommRing A]
    [Algebra k A] (πA : A →ₐ[k] k) (n : ℕ)
    (hfin₁ : Module.Finite k (A ⧸ RingHom.ker πA.toRingHom ^ (n + 2)))
    (hfin₀ : Module.Finite k (A ⧸ RingHom.ker πA.toRingHom ^ (n + 1))) :
    Function.Surjective (augQuotientTransition A πA n hfin₁ hfin₀).hom.left.hom := by
  rw [augQuotientTransition_hom_left_hom]
  exact Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))

/-- Nilpotent Nakayama surjectivity: a `k`-algebra map `φ : A →ₐ[k] B` into an augmented
`k`-algebra `(B, πB)` with `(ker πB)^N = ⊥` that is surjective modulo `(ker πB)^2` is surjective. -/
theorem surjective_of_surjective_mod_sq {k : Type u} [Field k]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (πB : B →ₐ[k] k) (φ : A →ₐ[k] B) {N : ℕ}
    (hN : RingHom.ker πB.toRingHom ^ N = ⊥)
    (hmod2 : ∀ b : B, ∃ a : A, b - φ a ∈ RingHom.ker πB.toRingHom ^ 2) :
    Function.Surjective φ := by
  let I := RingHom.ker πB.toRingHom
  have hstep : ∀ m : ℕ, ∀ b ∈ I ^ m, ∃ a : A, b - φ a ∈ I ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro b _
      refine ⟨algebraMap k A (πB b), ?_⟩
      rw [pow_one, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
        sub_self]
    | succ m ih =>
      intro b hb
      rw [pow_succ] at hb
      refine Submodule.mul_induction_on hb (fun x hx y hy ↦ ?_) (fun x y hx hy ↦ ?_)
      · obtain ⟨a₁, ha₁⟩ := ih x hx
        obtain ⟨a₂, ha₂⟩ := hmod2 y
        refine ⟨a₁ * a₂, ?_⟩
        have hdecomp : x * y - φ (a₁ * a₂) =
            (x - φ a₁) * y + (x - (x - φ a₁)) * (y - φ a₂) := by
          rw [map_mul]
          ring
        rw [hdecomp]
        have h1 : (x - φ a₁) * y ∈ I ^ (m + 2) := by
          rw [pow_succ]
          exact Ideal.mul_mem_mul ha₁ hy
        have hx_sub : x - (x - φ a₁) ∈ I ^ m :=
          Ideal.sub_mem _ hx (Ideal.pow_le_pow_right (Nat.le_succ m) ha₁)
        have h2 : (x - (x - φ a₁)) * (y - φ a₂) ∈ I ^ (m + 2) := by
          rw [pow_add]
          exact Ideal.mul_mem_mul hx_sub ha₂
        exact Ideal.add_mem _ h1 h2
      · obtain ⟨a₁, ha₁⟩ := hx
        obtain ⟨a₂, ha₂⟩ := hy
        refine ⟨a₁ + a₂, ?_⟩
        have heq : x + y - φ (a₁ + a₂) = (x - φ a₁) + (y - φ a₂) := by
          rw [map_add]
          ring
        rw [heq]
        exact Ideal.add_mem _ ha₁ ha₂
  have happrox : ∀ t : ℕ, ∀ b : B, ∃ a : A, b - φ a ∈ I ^ t := by
    intro t
    induction t with
    | zero =>
      intro b
      exact ⟨0, by rw [pow_zero, Ideal.one_eq_top]; trivial⟩
    | succ t ih =>
      intro b
      obtain ⟨a₁, ha₁⟩ := ih b
      obtain ⟨a₂, ha₂⟩ := hstep t (b - φ a₁) ha₁
      refine ⟨a₁ + a₂, ?_⟩
      have heq : b - φ (a₁ + a₂) = (b - φ a₁) - φ a₂ := by
        rw [map_add]
        ring
      rw [heq]
      exact ha₂
  intro b
  obtain ⟨a, ha⟩ := happrox N b
  rw [hN, Ideal.mem_bot, sub_eq_zero] at ha
  exact ⟨a, ha.symm⟩

end ArtinQuotients

/-! ### 3. Filtered Colimit of Finite-Type Quotients of Subalgebras of `k⟦X⟧` -/

section FilteredSubalgebras

/-- Finite subsets of `P` containing a fixed base finset `S₀`, ordered by inclusion. -/
private abbrev FinSub {P : Type u} (S₀ : Finset P) : Type u :=
  { S : Finset P // S₀ ⊆ S }

private instance isFiltered_finSub {P : Type u} (S₀ : Finset P) :
    IsFiltered (FinSub S₀) where
  cocone_objs S₁ S₂ := by
    classical
    exact ⟨⟨S₁.1 ∪ S₂.1, S₁.2.trans Finset.subset_union_left⟩,
      homOfLE Finset.subset_union_left, homOfLE Finset.subset_union_right, trivial⟩
  cocone_maps {_ S₂} _ _ := ⟨S₂, 𝟙 S₂, Subsingleton.elim _ _⟩
  nonempty := ⟨⟨S₀, Finset.Subset.rfl⟩⟩

/-- The `k`-subalgebra of `k⟦X₀, …, X_{r-1}⟧` generated by the variables and a finset `S`. -/
noncomputable abbrev psSubalg {k : Type u} [Field k] {r : ℕ}
    (S : Finset (MvPowerSeries (Fin r) k)) : Subalgebra k (MvPowerSeries (Fin r) k) :=
  Algebra.adjoin k (Set.range (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) k) ∪ (S : Set _))

/-- The ideal of `psSubalg S` spanned by a family `f : Fin m → k⟦X⟧` lying in `S`. -/
noncomputable abbrev psSubalgIdeal {k : Type u} [Field k] {r m : ℕ}
    {S : Finset (MvPowerSeries (Fin r) k)}
    (f : Fin m → MvPowerSeries (Fin r) k) (hf : ∀ j, f j ∈ S) : Ideal (psSubalg S) :=
  Ideal.span (Set.range fun j : Fin m ↦
    (⟨f j, Algebra.subset_adjoin (Or.inr (hf j))⟩ : psSubalg S))

/-- The canonical projection `psSubalg S ⧸ psSubalgIdeal f hf →ₐ[k] R` induced by `φ`. -/
noncomputable def psSubalgProj {k : Type u} [Field k] {r m : ℕ}
    {R : Type u} [CommRing R] [Algebra k R]
    (φ : MvPowerSeries (Fin r) k →ₐ[k] R)
    {S : Finset (MvPowerSeries (Fin r) k)}
    (f : Fin m → MvPowerSeries (Fin r) k) (hf : ∀ j, f j ∈ S)
    (hf0 : ∀ j, φ (f j) = 0) :
    psSubalg S ⧸ psSubalgIdeal f hf →ₐ[k] R :=
  Ideal.Quotient.liftₐ (psSubalgIdeal f hf) (φ.comp (psSubalg S).val) (fun x hx ↦ by
    have hsub : psSubalgIdeal f hf ≤ RingHom.ker (φ.comp (psSubalg S).val).toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact hf0 j
    exact hsub hx)

/-- Evaluating `psSubalgProj φ f hf hf0` on the coset of `x : psSubalg S` yields `φ x.1`. -/
@[simp, grind =]
theorem psSubalgProj_mk {k : Type u} [Field k] {r m : ℕ}
    {R : Type u} [CommRing R] [Algebra k R]
    (φ : MvPowerSeries (Fin r) k →ₐ[k] R)
    {S : Finset (MvPowerSeries (Fin r) k)}
    (f : Fin m → MvPowerSeries (Fin r) k) (hf : ∀ j, f j ∈ S)
    (hf0 : ∀ j, φ (f j) = 0) (x : psSubalg S) :
    psSubalgProj φ f hf hf0 (Ideal.Quotient.mk (psSubalgIdeal f hf) x) = φ x.1 := rfl

private theorem psSubalg_mono {k : Type u} [Field k] {r : ℕ}
    {S₁ S₂ : Finset (MvPowerSeries (Fin r) k)} (hle : S₁ ⊆ S₂) :
    psSubalg S₁ ≤ psSubalg S₂ :=
  Algebra.adjoin_mono (Set.union_subset_union_right _ (Finset.coe_subset.mpr hle))

private noncomputable def psSubalgTrans {k : Type u} [Field k] {r m : ℕ}
    (f : Fin m → MvPowerSeries (Fin r) k)
    {S₁ S₂ : Finset (MvPowerSeries (Fin r) k)} (hle : S₁ ⊆ S₂)
    (hf₁ : ∀ j, f j ∈ S₁) (hf₂ : ∀ j, f j ∈ S₂) :
    psSubalg S₁ ⧸ psSubalgIdeal f hf₁ →ₐ[k] psSubalg S₂ ⧸ psSubalgIdeal f hf₂ :=
  Ideal.quotientMapₐ (psSubalgIdeal f hf₂) (Subalgebra.inclusion (psSubalg_mono hle)) (by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨j, rfl⟩)

private noncomputable abbrev psSubalgDiagram {k : Type u} [Field k] {r m : ℕ}
    (f : Fin m → MvPowerSeries (Fin r) k)
    (S₀ : Finset (MvPowerSeries (Fin r) k)) (hf_S₀ : ∀ j, f j ∈ S₀) :
    FinSub S₀ ⥤ CommAlgCat.{u} k where
  obj S := CommAlgCat.of k (psSubalg S.1 ⧸ psSubalgIdeal f (fun j ↦ S.2 (hf_S₀ j)))
  map {S₁ S₂} h := CommAlgCat.ofHom (psSubalgTrans f (leOfHom h) _ _)
  map_id S := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rfl
  map_comp {S₁ S₂ S₃} h₁ h₂ := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rfl

private noncomputable abbrev psSubalgCocone {k : Type u} [Field k] {r m : ℕ}
    (R : CommAlgCat.{u} k) (φ : MvPowerSeries (Fin r) k →ₐ[k] R)
    (f : Fin m → MvPowerSeries (Fin r) k) (hf0 : ∀ j, φ (f j) = 0)
    (S₀ : Finset (MvPowerSeries (Fin r) k)) (hf_S₀ : ∀ j, f j ∈ S₀) :
    Cocone (psSubalgDiagram f S₀ hf_S₀) where
  pt := R
  ι :=
    { app := fun S ↦ CommAlgCat.ofHom (psSubalgProj φ f (fun j ↦ S.2 (hf_S₀ j)) hf0)
      naturality := fun {S₁ S₂} h ↦ by
        apply CommAlgCat.hom_ext
        apply AlgHom.ext
        intro q
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        rfl }

private theorem psSubalg_cocone_mk_eq {k : Type u} [Field k] {r m : ℕ}
    {f : Fin m → MvPowerSeries (Fin r) k}
    {S₀ : Finset (MvPowerSeries (Fin r) k)} {hf_S₀ : ∀ j, f j ∈ S₀}
    (c : Cocone (psSubalgDiagram f S₀ hf_S₀))
    {S₁ S₂ : FinSub S₀} (x₁ : psSubalg S₁.1) (x₂ : psSubalg S₂.1)
    (hval : (x₁ : MvPowerSeries (Fin r) k) = (x₂ : MvPowerSeries (Fin r) k)) :
    (c.ι.app S₁).hom (Ideal.Quotient.mk (psSubalgIdeal f (fun j ↦ S₁.2 (hf_S₀ j))) x₁) =
      (c.ι.app S₂).hom (Ideal.Quotient.mk (psSubalgIdeal f (fun j ↦ S₂.2 (hf_S₀ j))) x₂) := by
  classical
  let S₃ : FinSub S₀ := ⟨S₁.1 ∪ S₂.1, S₁.2.trans Finset.subset_union_left⟩
  have h13 : S₁ ≤ S₃ := Finset.subset_union_left
  have h23 : S₂ ≤ S₃ := Finset.subset_union_right
  have hw1 := congrArg (fun m ↦ m.hom (Ideal.Quotient.mk _ x₁)) (c.w (homOfLE h13))
  have hw2 := congrArg (fun m ↦ m.hom (Ideal.Quotient.mk _ x₂)) (c.w (homOfLE h23))
  simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at hw1 hw2
  let y₁ : psSubalg S₃.1 := ⟨x₁.1, psSubalg_mono h13 x₁.2⟩
  let y₂ : psSubalg S₃.1 := ⟨x₂.1, psSubalg_mono h23 x₂.2⟩
  have hmk1 : ((psSubalgDiagram f S₀ hf_S₀).map (homOfLE h13)).hom (Ideal.Quotient.mk _ x₁) =
      Ideal.Quotient.mk (psSubalgIdeal f (fun j ↦ S₃.2 (hf_S₀ j))) y₁ := rfl
  have hmk2 : ((psSubalgDiagram f S₀ hf_S₀).map (homOfLE h23)).hom (Ideal.Quotient.mk _ x₂) =
      Ideal.Quotient.mk (psSubalgIdeal f (fun j ↦ S₃.2 (hf_S₀ j))) y₂ := rfl
  rw [← hw1, ← hw2, hmk1, hmk2]
  exact congrArg (fun z : psSubalg S₃.1 ↦
    (c.ι.app S₃).hom (Ideal.Quotient.mk (psSubalgIdeal f (fun j ↦ S₃.2 (hf_S₀ j))) z))
    (Subtype.ext hval)

private noncomputable def psSubalgStageOf {k : Type u} {r : ℕ}
    (S₀ : Finset (MvPowerSeries (Fin r) k)) (p : MvPowerSeries (Fin r) k) : FinSub S₀ :=
  by
    classical
    exact ⟨S₀ ∪ {p}, Finset.subset_union_left⟩

private noncomputable def psSubalgElemOf {k : Type u} [Field k] {r : ℕ}
    (S₀ : Finset (MvPowerSeries (Fin r) k)) (p : MvPowerSeries (Fin r) k) :
    psSubalg (psSubalgStageOf S₀ p).1 :=
  ⟨p, by
    classical
    exact Algebra.subset_adjoin (Or.inr (Finset.mem_union_right _ (Finset.mem_singleton_self p)))⟩

private noncomputable def psSubalgCoconePSMap {k : Type u} [Field k] {r m : ℕ}
    {f : Fin m → MvPowerSeries (Fin r) k}
    {S₀ : Finset (MvPowerSeries (Fin r) k)} {hf_S₀ : ∀ j, f j ∈ S₀}
    (c : Cocone (psSubalgDiagram f S₀ hf_S₀)) : MvPowerSeries (Fin r) k →ₐ[k] c.pt where
  toFun p := (c.ι.app (psSubalgStageOf S₀ p)).hom
    (Ideal.Quotient.mk (psSubalgIdeal f (fun j ↦ (psSubalgStageOf S₀ p).2 (hf_S₀ j)))
      (psSubalgElemOf S₀ p))
  map_one' := by
    let Sbase : FinSub S₀ := ⟨S₀, Finset.Subset.rfl⟩
    rw [psSubalg_cocone_mk_eq c (psSubalgElemOf S₀ 1) (1 : psSubalg Sbase.1) rfl]
    exact map_one _
  map_mul' p q := by
    classical
    let Spq : FinSub S₀ := ⟨S₀ ∪ {p, q}, Finset.subset_union_left⟩
    let xp : psSubalg Spq.1 := ⟨p, Algebra.subset_adjoin (Or.inr
      (Finset.mem_union_right _ (by simp)))⟩
    let xq : psSubalg Spq.1 := ⟨q, Algebra.subset_adjoin (Or.inr
      (Finset.mem_union_right _ (by simp)))⟩
    rw [psSubalg_cocone_mk_eq c (psSubalgElemOf S₀ (p * q)) (xp * xq) rfl,
      psSubalg_cocone_mk_eq c (psSubalgElemOf S₀ p) xp rfl,
      psSubalg_cocone_mk_eq c (psSubalgElemOf S₀ q) xq rfl]
    change (c.ι.app Spq).hom (Ideal.Quotient.mk _ (xp * xq)) = _
    rw [map_mul, map_mul]
  map_zero' := by
    let Sbase : FinSub S₀ := ⟨S₀, Finset.Subset.rfl⟩
    rw [psSubalg_cocone_mk_eq c (psSubalgElemOf S₀ 0) (0 : psSubalg Sbase.1) rfl]
    exact map_zero _
  map_add' p q := by
    classical
    let Spq : FinSub S₀ := ⟨S₀ ∪ {p, q}, Finset.subset_union_left⟩
    let xp : psSubalg Spq.1 := ⟨p, Algebra.subset_adjoin (Or.inr
      (Finset.mem_union_right _ (by simp)))⟩
    let xq : psSubalg Spq.1 := ⟨q, Algebra.subset_adjoin (Or.inr
      (Finset.mem_union_right _ (by simp)))⟩
    rw [psSubalg_cocone_mk_eq c (psSubalgElemOf S₀ (p + q)) (xp + xq) rfl,
      psSubalg_cocone_mk_eq c (psSubalgElemOf S₀ p) xp rfl,
      psSubalg_cocone_mk_eq c (psSubalgElemOf S₀ q) xq rfl]
    change (c.ι.app Spq).hom (Ideal.Quotient.mk _ (xp + xq)) = _
    rw [map_add, map_add]
  commutes' a := by
    let Sbase : FinSub S₀ := ⟨S₀, Finset.Subset.rfl⟩
    rw [psSubalg_cocone_mk_eq c (psSubalgElemOf S₀ (algebraMap k _ a))
      (algebraMap k (psSubalg Sbase.1) a) rfl]
    change (c.ι.app Sbase).hom (algebraMap k _ a) = algebraMap k c.pt a
    exact (c.ι.app Sbase).hom.commutes a

private theorem psSubalgCoconePSMap_ker {k : Type u} [Field k] {r m : ℕ}
    {R : CommAlgCat.{u} k} (φ : MvPowerSeries (Fin r) k →ₐ[k] R)
    (f : Fin m → MvPowerSeries (Fin r) k)
    (hI : RingHom.ker φ.toRingHom = Ideal.span (Set.range f))
    (S₀ : Finset (MvPowerSeries (Fin r) k)) (hf_S₀ : ∀ j, f j ∈ S₀)
    (c : Cocone (psSubalgDiagram f S₀ hf_S₀)) :
    ∀ p ∈ RingHom.ker φ, psSubalgCoconePSMap c p = 0 := by
  classical
  intro p hp
  have hp' : p ∈ RingHom.ker φ.toRingHom := hp
  rw [hI, Ideal.mem_span_range_iff_exists_fun] at hp'
  obtain ⟨a, ha⟩ := hp'
  let S' : FinSub S₀ := ⟨S₀ ∪ ({p} ∪ Finset.univ.image a), Finset.subset_union_left⟩
  let a' : Fin m → psSubalg S'.1 := fun j ↦
    ⟨a j, Algebra.subset_adjoin (Or.inr (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ j)))))⟩
  let p' : psSubalg S'.1 :=
    ⟨p, Algebra.subset_adjoin (Or.inr (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_singleton_self p))))⟩
  have hp'_eq : p' = ∑ j : Fin m,
      a' j * (⟨f j, Algebra.subset_adjoin (Or.inr (S'.2 (hf_S₀ j)))⟩ : psSubalg S'.1) := by
    apply Subtype.ext
    simpa [p', a'] using ha.symm
  have hp'_mem : p' ∈ psSubalgIdeal f (fun j ↦ S'.2 (hf_S₀ j)) := by
    rw [hp'_eq]
    exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  change (c.ι.app (psSubalgStageOf S₀ p)).hom
    (Ideal.Quotient.mk _ (psSubalgElemOf S₀ p)) = 0
  rw [psSubalg_cocone_mk_eq c (psSubalgElemOf S₀ p) p' rfl,
    Ideal.Quotient.eq_zero_iff_mem.mpr hp'_mem, map_zero]

private noncomputable def psSubalgCocone_isColimit {k : Type u} [Field k] {r m : ℕ}
    (R : CommAlgCat.{u} k) (φ : MvPowerSeries (Fin r) k →ₐ[k] R)
    (hφ_surj : Function.Surjective φ)
    (f : Fin m → MvPowerSeries (Fin r) k)
    (hI : RingHom.ker φ.toRingHom = Ideal.span (Set.range f))
    (hf0 : ∀ j, φ (f j) = 0)
    (S₀ : Finset (MvPowerSeries (Fin r) k)) (hf_S₀ : ∀ j, f j ∈ S₀) :
    IsColimit (psSubalgCocone R φ f hf0 S₀ hf_S₀) where
  desc c := CommAlgCat.ofHom
    ((Ideal.Quotient.liftₐ (RingHom.ker φ) (psSubalgCoconePSMap c)
      (psSubalgCoconePSMap_ker φ f hI S₀ hf_S₀ c)).comp
      (Ideal.quotientKerAlgEquivOfSurjective hφ_surj).symm.toAlgHom)
  fac c S := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    simp only [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, AlgHom.comp_apply]
    have hsymm : (Ideal.quotientKerAlgEquivOfSurjective hφ_surj).symm
        (psSubalgProj φ f (fun j ↦ S.2 (hf_S₀ j)) hf0 (Ideal.Quotient.mk _ x)) =
        Ideal.Quotient.mk (RingHom.ker φ) x.1 := by
      apply (Ideal.quotientKerAlgEquivOfSurjective hφ_surj).injective
      rw [AlgEquiv.apply_symm_apply]
      rfl
    rw [AlgEquiv.coe_toAlgHom, hsymm]
    exact psSubalg_cocone_mk_eq c (psSubalgElemOf S₀ x.1) x rfl
  uniq c m hm := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro r
    obtain ⟨p, rfl⟩ := hφ_surj r
    have hstep := congrArg
      (fun h ↦ h.hom (Ideal.Quotient.mk _ (psSubalgElemOf S₀ p))) (hm (psSubalgStageOf S₀ p))
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at hstep
    have hsymm : (Ideal.quotientKerAlgEquivOfSurjective hφ_surj).symm (φ p) =
        Ideal.Quotient.mk (RingHom.ker φ) p := by
      apply (Ideal.quotientKerAlgEquivOfSurjective hφ_surj).injective
      rw [AlgEquiv.apply_symm_apply]
      rfl
    change m.hom (φ p) = _
    rw [CommAlgCat.hom_ofHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hsymm]
    exact hstep

/-- Given a surjective `k`-algebra map `φ : k⟦X₀, …, X_{r-1}⟧ →ₐ[k] R` with finitely generated
kernel `Ideal.span (Set.range f)` and a base finset `S₀` containing `Set.range f`, descend any
section `ξ ∈ F(R)` of a limit-preserving functor `F` to some finite-type quotient
`psSubalg S₁ ⧸ psSubalgIdeal f`. -/
theorem exists_subalgebra_stage_descent {k : Type u} [Field k] {r m : ℕ}
    (F : CommAlgCat.{u} k ⥤ Type u) [CommAlgCat.IsLimitPreserving F]
    (R : CommAlgCat.{u} k)
    (φ : MvPowerSeries (Fin r) k →ₐ[k] R) (hφ_surj : Function.Surjective φ)
    (f : Fin m → MvPowerSeries (Fin r) k)
    (hI : RingHom.ker φ.toRingHom = Ideal.span (Set.range f))
    (S₀ : Finset (MvPowerSeries (Fin r) k))
    (hf_S₀ : ∀ j, f j ∈ S₀) (ξ : F.obj R) :
    ∃ (S₁ : Finset (MvPowerSeries (Fin r) k)) (hS₀₁ : S₀ ⊆ S₁)
      (ηD : F.obj (CommAlgCat.of k
        (psSubalg S₁ ⧸ psSubalgIdeal f (fun j ↦ hS₀₁ (hf_S₀ j))))),
      F.map (CommAlgCat.ofHom (psSubalgProj φ f (fun j ↦ hS₀₁ (hf_S₀ j)) (fun j ↦
        RingHom.mem_ker.mp (hI.symm ▸ Ideal.subset_span ⟨j, rfl⟩)))) ηD = ξ := by
  have hf0 : ∀ j, φ (f j) = 0 := fun j ↦
    RingHom.mem_ker.mp (hI.symm ▸ Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨S₁, ηD, hηD⟩ := CommAlgCat.IsLimitPreserving.exists_stage_of_isColimit
    (psSubalgCocone_isColimit R φ hφ_surj f hI hf0 S₀ hf_S₀) ξ
  exact ⟨S₁.1, S₁.2, ηD, hηD⟩

end FilteredSubalgebras

end TauCeti.Deformation
